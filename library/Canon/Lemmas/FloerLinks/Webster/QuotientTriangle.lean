import Canon.Lemmas.FloerLinks.Homology.ConcentratedTriangle
import Canon.Lemmas.FloerLinks.Homology.GradedExact
import Canon.Lemmas.FloerLinks.Homology.SyzygyBalance
import Canon.Lemmas.FloerLinks.Webster.SlopeRecursion
import Canon.Lemmas.GradedModule.InduceFinite

/-!
# Slope one for a quotient of a ring with slope one

Let a block `A` of a tensor product algebra be the quotient of a graded algebra `T` whose
finite-dimensional modules have resolutions of slope `D`, and let the kernel `I` be resolved on
the right, idempotent by idempotent, by terms killed on `A`-modules except at one place `L ≥ 1`,
of shifts at least `s ≥ (L + 1) D`.  Then the block has resolutions in `C↑`.

## Main results

* `FloerLinks.Webster.exists_triangle_of_quotient`
* `FloerLinks.Webster.hasUpperResolutions_of_quotient`
-/

universe w u v w' w''

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster GradedModuleCatB

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- An element of a complex is hit when its components are. -/
theorem exists_eq_of_components {X Y : Mod C Q D ls ν} (f : X ⟶ Y) {y : Y.obj}
    (h : ∀ j, ∃ x, f.hom.1 x = GradedModule.component Y.obj.isInternal j y) :
    ∃ x, f.hom.1 x = y := by
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component Y.obj.isInternal y
  choose x hx using h
  exact ⟨∑ j ∈ s, x j, by rw [map_sum, Finset.sum_congr rfl fun j _ => hx j, hs]⟩

/-- A complex of modules is exact where it is so on homogeneous elements. -/
theorem exact_of_homogeneous (S : ShortComplex (Mod C Q D ls ν))
    (h : ∀ j, ∀ y ∈ S.X₂.obj.deg j, S.g.hom.1 y = 0 → ∃ x, S.f.hom.1 x = y) : S.Exact := by
  have := preservesHomology_forget C Q D ls ν
  rw [← S.exact_map_iff_of_faithful (TensorProductAlgebra.FMod.forget _ _ Q ls ν),
    ShortComplex.moduleCat_exact_iff]
  intro (y : S.X₂.obj) (hy : S.g.hom.1 y = 0)
  exact exists_eq_of_components C Q D ls ν S.f fun j =>
    h j _ (GradedModule.component_mem _ j y) (by rw [map_component, hy]; exact map_zero _)

/-- Homology vanishes in the degrees in which homogeneous cycles are boundaries. -/
theorem isLow_homology (S : ShortComplex (Mod C Q D ls ν)) {m : ℤ}
    (h : ∀ j ≤ m, ∀ y ∈ S.X₂.obj.deg j, S.g.hom.1 y = 0 → ∃ x, S.f.hom.1 x = y) :
    IsLow C Q D ls ν m S.homology := fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => by
  have := preservesHomology_forget C Q D ls ν
  have hsurj : Function.Surjective S.homologyπ.hom.1 := (ModuleCat.epi_iff_surjective
    ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map S.homologyπ)).1 inferInstance
  have hinj : Function.Injective S.iCycles.hom.1 := (ModuleCat.mono_iff_injective
    ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map S.iCycles)).1 inferInstance
  obtain ⟨z, rfl⟩ := hsurj y
  rw [← GradedModule.component_of_mem S.homology.obj.isInternal hy, ← map_component]
  set z' := GradedModule.component S.cycles.obj.isInternal j z
  obtain ⟨x, hx⟩ := h j hj (S.iCycles.hom.1 z')
    (S.iCycles.hom.2 j _ (GradedModule.component_mem _ j z))
    (congrArg (fun t : S.cycles ⟶ S.X₃ => t.hom.1 z') S.iCycles_g)
  rw [show z' = S.toCycles.hom.1 x from hinj (hx.symm.trans
    (congrArg (fun t : S.X₁ ⟶ S.X₂ => t.hom.1 x) S.toCycles_i).symm)]
  exact congrArg (fun t : S.X₁ ⟶ S.homology => t.hom.1 x) S.toCycles_comp_homologyπ

variable {T : Type (max u v)} [Ring T] [Algebra k T] {deg : ℤ → Submodule k T} [GradedAlgebra deg]
  (φ : T →+* TensorProductAlgebra Q ls ν)
  (hφ : ∀ n, ∀ a ∈ deg n,
    φ a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν n)
  (hk : ∀ (c : k) a, φ (c • a) = c • φ a) (hsurj : Function.Surjective φ)
  {σ : Type w'} {e : σ → T} {J : Type w''} [Fintype J] {zz : J → σ} {K : J → Set T}
  (R : ∀ j, IdemResolution e deg (zz j) (K j)) (he : ∀ s, e s * e s = e s)
  (he0 : ∀ s, e s ∈ deg 0) (hKI : ∀ j, ∀ r ∈ K j, φ r = 0)
  (hIK : ∀ j r, φ r = 0 → e (zz j) * r ∈ K j) (hone : φ (∑ j, e (zz j)) = 1) {L : ℕ} {s : ℤ}
  (hL : 1 ≤ L) (hmid : ∀ j n a, n + 1 ≠ L → φ (e ((R j).seq (n + 1) a)) = 0)
  (hlast : ∀ j n a, n + 1 = L → s ≤ (R j).shift (n + 1) a)
  {Low : ℤ → ObjectProperty (GradedModuleCatB deg)}
  (hLow : ∀ n P, Low n P → Module.Finite T P ∧ ∀ j ≤ n, P.deg j = ⊥)

include hsurj he he0 hKI hIK hone hL hmid hlast hLow in
/-- **The triangle of the quotient.** A resolution over `T` of a module of the block that vanishes
up to `m` gives a triangle on a complex of projectives of the same bounds and the shift by `L + 1`
of a module that vanishes up to `m + s`. -/
theorem exists_triangle_of_quotient [HasDerivedCategory.{w} (Mod C Q D ls ν)] {m b : ℤ}
    (M : Mod C Q D ls ν) (hM : IsLow C Q D ls ν m M)
    (hres : IsResolvable Low (D : ℤ) b
      ((GradedModuleCatB.restrict φ.toNonUnitalRingHom hφ).obj M.obj)) :
    ∃ (Y : Mod C Q D ls ν) (R : CochainComplex (Mod C Q D ls ν) ℤ) (n : ℤ)
      (U : Triangle (DerivedCategory (Mod C Q D ls ν))), IsLow C Q D ls ν (m + s) Y ∧
        R.IsStrictlyLE n ∧ (∀ i, Projective (R.X i)) ∧
        (∀ p : ℤ, IsLow C Q D ls ν (b + p * D) (R.X (-p))) ∧ U ∈ distTriang _ ∧
        Nonempty (DerivedCategory.Q.obj R ≅ U.obj₁) ∧
        Nonempty ((DerivedCategory.singleFunctor _ 0).obj M ≅ U.obj₂) ∧
        Nonempty (((DerivedCategory.singleFunctor _ 0).obj Y)⟦((L + 1 : ℕ) : ℤ)⟧ ≅ U.obj₃) := by
  let F := GradedModuleCatB.induce φ.toNonUnitalRingHom hφ
  choose cP cπ hcproj hclow hcepi hcres using
    fun (x : {x : ℤ × GradedModuleCatB deg // IsResolvable Low (D : ℤ) x.1 x.2}) =>
      x.2.exists_cover
  let sq : ℕ → {x : ℤ × GradedModuleCatB deg // IsResolvable Low (D : ℤ) x.1 x.2} := fun p =>
    Nat.rec ⟨(b, (GradedModuleCatB.restrict φ.toNonUnitalRingHom hφ).obj M.obj), hres⟩
      (fun _ x => ⟨(x.1.1 + D, kernel (cπ x)), hcres x⟩) p
  have hsq : ∀ p : ℕ, (sq p).1.1 = b + p * D := fun p => by
    induction p with
    | zero => simp [sq]
    | succ p ih =>
      show (sq p).1.1 + D = _
      rw [ih]
      push_cast
      ring
  let P (p : ℕ) : GradedModuleCatB deg := cP (sq p)
  let π (p : ℕ) : P p ⟶ (sq p).1.2 := cπ (sq p)
  let ι (p : ℕ) : (sq (p + 1)).1.2 ⟶ P p := kernel.ι (cπ (sq p))
  have hepi : ∀ p, Function.Surjective (π p).1 := fun p =>
    @surjective_of_epi_hom _ _ _ _ _ _ _ _ _ (π p) (hcepi (sq p))
  have hinj : ∀ p, Function.Injective (ι p).1 := fun p => injective_of_mono (kernel.ι (cπ (sq p)))
  have hzero : ∀ p y, (π p).1 ((ι p).1 y) = 0 := fun p y =>
    congrArg (fun t : _ ⟶ (sq p).1.2 => t.1 y) (kernel.condition (π p))
  have hex : ∀ p x, (π p).1 x = 0 → ∃ y, (ι p).1 y = x := fun p x hx => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (kernelIsKernel (π p)) (kernelι (π p))
      (kernelι_comp (π p))
    exact ⟨l.1 ⟨x, hx⟩, congrArg (fun t : kernelObj (π p) ⟶ P p => t.1 ⟨x, hx⟩) hl⟩
  have hproj : ∀ p, Module.Projective T (P p) := fun p => by
    have := (hLow _ _ (hclow (sq p))).1
    refine (isFGProjective_of_exists_section (P p) fun N _ g hg => ?_).2
    have : Epi g := ⟨fun a b hab => hom_ext_apply fun y => by
      obtain ⟨x, rfl⟩ := hg y
      exact congrArg (fun t : N ⟶ _ => t.1 x) hab⟩
    exact (hcproj (sq p)).factors (𝟙 (P p)) g
  let X (p : ℕ) : Mod C Q D ls ν := ⟨F.obj (P p), by
    have := (hLow _ _ (hclow (sq p))).1
    exact (finiteModules_iff_finite C Q D ls ν _).2
      (finite_induce_obj φ hφ (P p) hsurj)⟩
  let dR (p : ℕ) : X (p + 1) ⟶ X p := ObjectProperty.homMk (F.map (π (p + 1) ≫ ι p))
  have hdd : ∀ p, dR (p + 1) ≫ dR p = 0 := fun p => ObjectProperty.hom_ext _ (hom_ext_apply
    fun y => by
      obtain ⟨v, rfl⟩ := surjective_induceMk_one φ (P (p + 1 + 1)) hsurj y
      show induceMk φ.toNonUnitalRingHom (P p) 1
        ((ι p).1 ((π (p + 1)).1 ((ι (p + 1)).1 ((π (p + 1 + 1)).1 v)))) =
          (0 : (F.obj (P p)).carrier)
      refine Eq.trans (congrArg (fun z => induceMk φ.toNonUnitalRingHom (P p) 1 ((ι p).1 z))
        (hzero (p + 1) ((π (p + 1 + 1)).1 v))) ?_
      exact (congrArg _ (map_zero (ι p).1)).trans (induceMk_zero_right _ _ 1))
  let Rc : ChainComplex (Mod C Q D ls ν) ℕ := ChainComplex.of X dR hdd
  let f : Rc.X 0 ⟶ M :=
    ObjectProperty.homMk (induceLiftHom φ.toNonUnitalRingHom hφ (N := M.obj) (π 0))
  have hf_apply : ∀ v : P 0, f.hom.1 (induceMk φ.toNonUnitalRingHom (P 0) 1 v) =
      (restrictCarrier φ.toNonUnitalRingHom M.obj).subtype ((π 0).1 v) := fun v =>
    (induceLiftHom_mk φ.toNonUnitalRingHom hφ (N := M.obj) (π 0) 1 v).trans (one_smul _ _)
  have : Epi f := GradedModuleCatB.epi_of_surjective f fun x => by
    obtain ⟨v, hv⟩ := hepi 0 (⟨x, by
      show φ 1 • x = x
      rw [map_one, one_smul]⟩ : restrictCarrier φ.toNonUnitalRingHom M.obj)
    exact ⟨_, (hf_apply v).trans (congrArg Subtype.val hv)⟩
  have hf : Rc.d 1 0 ≫ f = 0 := ObjectProperty.hom_ext _ (hom_ext_apply fun y => by
    obtain ⟨v, rfl⟩ := surjective_induceMk_one φ (P 1) hsurj y
    rw [show Rc.d 1 0 = dR 0 from ChainComplex.of_d X dR 0]
    refine (hf_apply ((ι 0).1 ((π 1).1 v))).trans ?_
    exact (congrArg (restrictCarrier φ.toNonUnitalRingHom M.obj).subtype
      (hzero 0 ((π 1).1 v))).trans rfl)
  have hex₀ : (ShortComplex.mk _ f hf).Exact := exact_of_homogeneous C Q D ls ν _ fun j y _ hy => by
    obtain ⟨v, rfl⟩ := surjective_induceMk_one φ (P 0) hsurj y
    obtain ⟨z, rfl⟩ := hex 0 v (Subtype.ext ((hf_apply v).symm.trans hy))
    obtain ⟨w, rfl⟩ := hepi 1 z
    exact ⟨induceMk φ.toNonUnitalRingHom (P 1) 1 w, by
      show (Rc.d 1 0).hom.1 _ = _
      rw [show Rc.d 1 0 = dR 0 from ChainComplex.of_d X dR 0]
      rfl⟩
  have hbound : ∀ p δ, (p + 1 ≠ L ∨ δ ≤ m + s) →
      ∀ y ∈ (Rc.X (p + 1)).obj.deg δ, (Rc.d (p + 1) p).hom.1 y = 0 →
        ∃ x, (Rc.d (p + 2) (p + 1)).hom.1 x = y := fun p δ h y hy hy0 => by
    obtain ⟨v, hv, rfl⟩ := exists_induceMk_one_eq φ hφ (P (p + 1)) hsurj hy
    rw [show Rc.d (p + 1) p = dR p from ChainComplex.of_d X dR p] at hy0
    obtain ⟨w, hw⟩ := exists_induceMk_boundary (M := fun p => (sq p).1.2) (P := P) φ R he he0 hKI
      hIK hone hmid hlast ι π hinj hepi hzero hex hproj (m := m)
      (fun a ha (x : restrictCarrier φ.toNonUnitalRingHom M.obj) => Subtype.ext (by
        show φ a • (x : M.obj) = 0
        rw [ha, zero_smul]))
      (fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext
        ((AddSubgroup.eq_bot_iff_forall _).1 (hM j hj) _ hx)) h hv hy0
    refine ⟨induceMk φ.toNonUnitalRingHom (P (p + 1 + 1)) 1 w, ?_⟩
    rw [show Rc.d (p + 2) (p + 1) = dR (p + 1) from ChainComplex.of_d X dR (p + 1)]
    exact hw
  have hexact : ∀ p, 1 ≤ p → p ≠ L → Rc.ExactAt p := fun p hp hpL => by
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [Rc.exactAt_iff' (p + 2) (p + 1) p (by simp) (by simp)]
    exact exact_of_homogeneous C Q D ls ν _ fun j => hbound p j (Or.inl hpL)
  obtain ⟨Y, U, hU, h₁, h₂, h₃, g, hg⟩ :=
    exists_triangle_of_exactAt Rc f hf hex₀ hL hexact
  refine ⟨Y, _, 0, U, ?_, inferInstance, fun i => ?_, fun p => ?_, hU, h₁, h₂, h₃⟩
  · obtain ⟨p, rfl⟩ : ∃ p', L = p' + 1 := ⟨L - 1, by omega⟩
    refine (IsLow.of_mono g ?_)
    let eH : Rc.homology (p + 1) ≅ (Rc.sc' (p + 2) (p + 1) p).homology :=
      ShortComplex.homologyMapIso (Rc.isoSc' (p + 2) (p + 1) p (by simp) (by simp))
    have : Mono eH.hom := @IsIso.mono_of_iso _ _ _ _ _ eH.isIso_hom
    exact IsLow.of_mono eH.hom
      (isLow_homology C Q D ls ν _ fun j hj => hbound p j (Or.inr hj))
  · by_cases hi : ∃ p : ℕ, -(p : ℤ) = i
    · obtain ⟨p, hp⟩ := hi
      refine Projective.of_iso (Rc.extendXIso ComplexShape.embeddingDownNat hp).symm ?_
      have := hproj p
      exact (projective_mod_iff C Q D ls ν (X p)).2 (projective_induce_obj φ hφ (P p))
    · exact IsZero.projective (Rc.isZero_extend_X _ i fun p hp => hi ⟨p, hp⟩)
  · by_cases hp : 0 ≤ p
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      refine IsLow.of_mono (Rc.extendXIso ComplexShape.embeddingDownNat
        (i := q) (i' := -(q : ℤ)) rfl).hom fun j hj => (AddSubgroup.eq_bot_iff_forall _).2
          fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := exists_induceMk_one_eq φ hφ (P q) hsurj hy
      have h0 := (hLow _ _ (hclow (sq q))).2 j (by rw [hsq]; exact hj)
      rw [(AddSubgroup.eq_bot_iff_forall _).1 h0 v hv]
      exact induceMk_zero_right _ _ 1
    · exact isLow_of_isZero C Q D ls ν _ _
        (Rc.isZero_extend_X _ (-p) fun q hq => by
          simp only [ComplexShape.embeddingDownNat_f] at hq
          omega)

include hφ hk hsurj he he0 hKI hIK hone hL hmid hlast hLow in
/-- **Slope one for the quotient.** -/
theorem hasUpperResolutions_of_quotient (hs : ((L + 1 : ℕ) : ℤ) * D ≤ s) {c : ℤ}
    (hres : ∀ (m : ℤ) (X : GradedModuleCatB deg), isFiniteDimensional k deg X →
      (∀ j ≤ m, X.deg j = ⊥) → IsResolvable Low (D : ℤ) (m - c) X) :
    HasUpperResolutions C Q D ls ν := by
  let := HasDerivedCategory.standard (Mod C Q D ls ν)
  exact hasUpperResolutions_of_triangles C Q D ls ν (Nat.succ_pos L) hs fun m M hM =>
    exists_triangle_of_quotient C Q D ls ν φ hφ hsurj R he he0 hKI hIK hone hL hmid hlast hLow M hM
      (hres m _ (isFiniteDimensional_restrict φ.toNonUnitalRingHom hφ hk M.obj M.2)
        fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext
          ((AddSubgroup.eq_bot_iff_forall _).1 (hM j hj) _ hx))

end FloerLinks.Webster

end
