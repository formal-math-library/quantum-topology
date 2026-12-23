/-
A resolution cut at the degree of the only cohomology of a derived tensor product.
-/
import Canon.Lemmas.FloerLinks.Webster.FiniteModules
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideTor
import Canon.Lemmas.FloerLinks.Webster.Moves.CutTransfer
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.Rigidity

/-!
# Values in one degree and cut resolutions

If the derived tensor product of a module `M` with a bimodule `P` is a nonzero module `M'` in one
cohomological degree, shifted, then that degree is not positive and a projective resolution of
`M` can be cut there: the last term of the cut resolution has no higher `Tor` against `P`, the
cut resolution stays exact below the cut after tensoring, and its cycles at the cut are `M'`.

## Main results

* `FloerLinks.Webster.isTorAcyclic_of_resolution`: a resolution that stays exact.
* `FloerLinks.Webster.exists_rightCutResolution`: cutting a projective resolution.
* `FloerLinks.Webster.exists_truncated_of_value`: the cut resolution of a value in one degree.
-/

universe u v

open CategoryTheory Limits MulOpposite HomologicalComplex

noncomputable section

namespace FloerLinks.Webster

open BalancedTensorProduct

section Tor

variable {A : Type u} [Ring A] {N : Type u} [AddCommGroup N] [Module A N]

/-- The zero map stays zero after tensoring. -/
theorem map_zero_id {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y]
    [Module Aᵐᵒᵖ Y] (z : BalancedTensorProduct A X N) :
    map (0 : X →ₗ[Aᵐᵒᵖ] Y) (LinearMap.id : N →ₗ[A] N) z = 0 :=
  DFunLike.congr_fun (addHom_ext (φ := map (0 : X →ₗ[Aᵐᵒᵖ] Y) (LinearMap.id : N →ₗ[A] N))
    (ψ := 0) fun x y => by simp) z

/-- A projective resolution that stays exact after tensoring with `N` shows that `Tor_{n + 1}`
with `N` vanishes. -/
theorem torVanishes_of_resolution :
    ∀ (n : ℕ) {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] {T : ℕ → Type u}
      [∀ q, AddCommGroup (T q)] [∀ q, Module Aᵐᵒᵖ (T q)] (e : T 0 →ₗ[Aᵐᵒᵖ] M)
      (d : ∀ q, T (q + 1) →ₗ[Aᵐᵒᵖ] T q), Function.Surjective e → Function.Exact (d 0) e →
      (∀ q, Function.Exact (d (q + 1)) (d q)) → (∀ q, Module.Projective Aᵐᵒᵖ (T q)) →
      (∀ q, Function.Exact (map (d (q + 1)) (LinearMap.id : N →ₗ[A] N))
        (map (d q) LinearMap.id)) →
      TorVanishes A M n N := by
  intro n
  induction n with
  | zero =>
    intro M _ _ T _ _ e d he h0 hd hp hN
    have := hp 0
    let d' := (d 0).codRestrict (LinearMap.ker e) fun x => h0.apply_apply_eq_zero x
    have hd' : Function.Surjective d' := fun y =>
      ((h0 y.1).1 y.2).imp fun x hx => Subtype.ext hx
    refine (torOneVanishes_iff_left (LinearMap.ker e).injective_subtype
      (LinearMap.exact_subtype_ker_map e) he).2 ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    obtain ⟨w, rfl⟩ := map_surjective (g := (LinearMap.id : N →ₗ[A] N)) hd'
      Function.surjective_id z
    rw [map_id_map_id] at hz
    obtain ⟨v, rfl⟩ := (hN 0 w).1 hz
    rw [map_id_map_id,
      show d' ∘ₗ d 1 = 0 from LinearMap.ext fun x =>
        Subtype.ext ((hd 0).apply_apply_eq_zero x)]
    exact map_zero_id v
  | succ n ih =>
    intro M _ _ T _ _ e d he h0 hd hp hN
    have := hp 0
    refine (torVanishes_succ_iff_left (LinearMap.ker e).injective_subtype
      (LinearMap.exact_subtype_ker_map e) he n).2 (ih (T := fun q => T (q + 1))
        ((d 0).codRestrict (LinearMap.ker e) fun x => h0.apply_apply_eq_zero x)
        (fun q => d (q + 1)) (fun y => ((h0 y.1).1 y.2).imp fun x hx => Subtype.ext hx)
        (fun x => ?_) (fun q => hd (q + 1)) (fun q => hp (q + 1)) fun q => hN (q + 1))
    rw [← hd 0 x, Subtype.ext_iff]
    rfl

/-- A module with a projective resolution that stays exact after tensoring with `N` has no higher
`Tor` against `N`. -/
theorem isTorAcyclic_of_resolution {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    {T : ℕ → Type u} [∀ q, AddCommGroup (T q)] [∀ q, Module Aᵐᵒᵖ (T q)]
    (e : T 0 →ₗ[Aᵐᵒᵖ] M) (d : ∀ q, T (q + 1) →ₗ[Aᵐᵒᵖ] T q) (he : Function.Surjective e)
    (h0 : Function.Exact (d 0) e) (hd : ∀ q, Function.Exact (d (q + 1)) (d q))
    (hp : ∀ q, Module.Projective Aᵐᵒᵖ (T q))
    (hN : ∀ q, Function.Exact (map (d (q + 1)) (LinearMap.id : N →ₗ[A] N))
      (map (d q) LinearMap.id)) : IsTorAcyclic A M N :=
  fun n => torVanishes_of_resolution n e d he h0 hd hp hN

end Tor

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

section Cut

/-- A map of modules of a block, as a map of the right modules. -/
abbrev asRightHom {M N : Mod C Q D ls ν} (f : M ⟶ N) : asRightModule M ⟶ asRightModule N :=
  ⟨asRightLinear f, f.hom.2⟩

/-- An exact sequence of modules of a block is exact on elements. -/
theorem exact_hom_of_exact {S : ShortComplex (Mod C Q D ls ν)} (hS : S.Exact) :
    Function.Exact S.f.hom.1 S.g.hom.1 := by
  have := preservesHomology_forget C Q D ls ν
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hS.map (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν))

/-- A zero module has no elements but zero. -/
theorem subsingleton_asRightModule {X : Mod C Q D ls ν} (h : IsZero X) :
    Subsingleton (asRightModule X) :=
  ⟨fun x y => (congrArg (fun f : X ⟶ X => f.hom.1 x) (h.eq_of_src (𝟙 X) 0)).trans
    (congrArg (fun f : X ⟶ X => f.hom.1 y) (h.eq_of_src (𝟙 X) 0)).symm⟩

/-- A projective module of a block is projective on the right. -/
theorem projective_asRightModule {X : Mod C Q D ls ν} (h : Projective X) :
    Module.Projective (TensorProductAlgebra Q ls ν)ᵐᵒᵖ (asRightModule X) :=
  have := (projective_mod_iff C Q D ls ν X).1 h
  projective_compHom_opComm (M := X.obj) (TensorProductAlgebra.flipHom Q ls)
    (TensorProductAlgebra.flip_flip Q ls)

/-- **A projective resolution cut at a degree.** The last term is the cokernel of the differential
into it, and below it nothing changes. -/
theorem exists_rightCutResolution :
    ∀ (t : ℕ) (N : Mod C Q D ls ν) (T : ℕ → Mod C Q D ls ν) (d : ∀ q, T (q + 1) ⟶ T q)
      (e : T 0 ⟶ N), Function.Surjective e.hom.1 → Function.Exact (d 0).hom.1 e.hom.1 →
      (∀ q, Function.Exact (d (q + 1)).hom.1 (d q).hom.1) → (∀ q, Projective (T q)) →
      ∃ (S : RightCutResolution (asRightModule N) t) (φ : ∀ q, asRightModule (T q) ⟶ S.term q),
        (∀ q, ∃ X : Mod C Q D ls ν, S.term q = asRightModule X) ∧
        (∀ x, S.aug.1 ((φ 0).1 x) = (asRightHom e).1 x) ∧
        (∀ q, q ≤ t → Function.Surjective (φ q).1) ∧
        (∀ q, q < t → Function.Injective (φ q).1) ∧
        (∀ q, q < t → ∀ x, (S.d q).1 ((φ (q + 1)).1 x) = (φ q).1 ((asRightHom (d q)).1 x)) ∧
        Function.Exact (asRightHom (d t)).1 (φ t).1 := by
  intro t
  induction t with
  | zero =>
    intro N T d e he h0 _ _
    obtain ⟨Z, hZ⟩ := (inferInstance : HasZeroObject (Mod C Q D ls ν)).zero
    have hZ : Subsingleton (asRightModule Z) := subsingleton_asRightModule hZ
    let term : ℕ → RightGradedModuleCat (grading C Q D ls ν) ℤ
      | 0 => asRightModule N
      | _ + 1 => asRightModule Z
    refine ⟨⟨term, fun _ => 0, 𝟙 _, Function.surjective_id, fun x => ?_, fun q x => ?_,
        fun q hq => ?_, fun q hq => absurd hq q.not_lt_zero⟩,
      fun q => match q with
        | 0 => asRightHom e
        | _ + 1 => 0,
      fun q => match q with
        | 0 => ⟨N, rfl⟩
        | _ + 1 => ⟨Z, rfl⟩,
      fun x => rfl, fun q hq => ?_, fun q hq => absurd hq q.not_lt_zero,
      fun q hq => absurd hq q.not_lt_zero, h0⟩
    · exact ⟨fun hx => ⟨0, (map_zero _).trans hx.symm⟩, fun ⟨y, hy⟩ => hy.symm⟩
    · exact ⟨fun _ => ⟨0, @Subsingleton.elim _ hZ _ _⟩, fun _ => rfl⟩
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      exact hZ
    · obtain rfl : q = 0 := by omega
      exact he
  | succ t ih =>
    intro N T d e he h0 hd hp
    obtain ⟨hker, hinj⟩ := exact_kernel_ι e
    have hw : d 0 ≫ e = 0 := ObjectProperty.hom_ext _
      (GradedModuleCatB.hom_ext_apply fun x => h0.apply_apply_eq_zero x)
    let d₀ := kernel.lift e (d 0) hw
    have hd₀ : ∀ x, (kernel.ι e).hom.1 (d₀.hom.1 x) = (d 0).hom.1 x := fun x =>
      congrArg (fun m => m.hom.1 x) (kernel.lift_ι e (d 0) hw)
    have hd₀' : Function.Exact (d 1).hom.1 d₀.hom.1 := fun x => by
      rw [← hd 0 x, ← hd₀]
      exact ⟨fun h => (congrArg _ h).trans (map_zero (kernel.ι e).hom.1),
        fun h => hinj (h.trans (map_zero (kernel.ι e).hom.1).symm)⟩
    obtain ⟨S, φ, hX, haug, hsur, hφ, hcomm, hlast⟩ := ih (kernel e) (fun q => T (q + 1))
      (fun q => d (q + 1)) d₀
      (fun z => ((h0 _).1 ((hker _).2 ⟨z, rfl⟩)).imp fun x hx => hinj ((hd₀ x).trans hx))
      hd₀' (fun q => hd (q + 1)) fun q => hp (q + 1)
    let term : ℕ → RightGradedModuleCat (grading C Q D ls ν) ℤ
      | 0 => asRightModule (T 0)
      | q + 1 => S.term q
    refine ⟨⟨term, fun q => match q with
        | 0 => S.aug ≫ asRightHom (kernel.ι e)
        | q + 1 => S.d q,
      asRightHom e, he, fun x => ?_, fun q => ?_, fun q hq => ?_, fun q hq => ?_⟩,
      fun q => match q with
        | 0 => 𝟙 _
        | q + 1 => φ q,
      fun q => match q with
        | 0 => ⟨T 0, rfl⟩
        | q + 1 => hX q,
      fun x => rfl, fun q hq => ?_, fun q hq => ?_, fun q hq x => ?_, hlast⟩
    · refine (hker x).trans ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨y, rfl⟩ := S.surjective_aug z
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨S.aug.1 y, rfl⟩
    · match q with
      | 0 =>
        intro x
        exact ⟨fun h => (S.exact_aug x).1 (hinj (h.trans (map_zero (kernel.ι e).hom.1).symm)),
          fun h => (congrArg (kernel.ι e).hom.1 ((S.exact_aug x).2 h)).trans
            (map_zero (kernel.ι e).hom.1)⟩
      | q + 1 => exact S.exact q
    · match q with
      | 0 => omega
      | q + 1 => exact S.subsingleton q (by omega)
    · match q with
      | 0 => exact projective_asRightModule (hp 0)
      | q + 1 => exact S.projective q (by omega)
    · match q with
      | 0 => exact Function.surjective_id
      | q + 1 => exact hsur q (by omega)
    · match q with
      | 0 => exact Function.injective_id
      | q + 1 => exact hφ q (by omega)
    · match q with
      | 0 => exact (congrArg (kernel.ι e).hom.1 (haug x)).trans (hd₀ x)
      | q + 1 => exact hcomm q (by omega) x

end Cut

section Comparison

variable {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {N : RightGradedModuleCat 𝒜 ℤ} {t : ℕ} (S : RightCutResolution N t)
  {T : ℕ → RightGradedModuleCat 𝒜 ℤ} {d : ∀ q, T (q + 1) ⟶ T q} {φ : ∀ q, T q ⟶ S.term q}
  {H : Type u} [AddCommGroup H] [Module A H]

omit [Algebra k A] in
/-- A bijective map stays injective after tensoring. -/
theorem injective_map_of_bijective {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y] {g : X →ₗ[Aᵐᵒᵖ] Y} (hg : Function.Bijective g) :
    Function.Injective (map g (LinearMap.id : H →ₗ[A] H)) :=
  Function.LeftInverse.injective (g := map (LinearEquiv.ofBijective g hg).symm.toLinearMap
    (LinearMap.id : H →ₗ[A] H)) fun z => by
      rw [map_id_map_id, show (LinearEquiv.ofBijective g hg).symm.toLinearMap ∘ₗ g = LinearMap.id
        from LinearMap.ext (LinearEquiv.ofBijective g hg).symm_apply_apply, map_id]

/-- A cut resolution stays exact below the cut after tensoring if a sequence does that maps onto
it, bijectively below the cut. -/
theorem isExactBelow_of_comparison (hsur : ∀ q, q ≤ t → Function.Surjective (φ q).1)
    (hinj : ∀ q, q < t → Function.Injective (φ q).1)
    (hcomm : ∀ q, q < t → ∀ x, (S.d q).1 ((φ (q + 1)).1 x) = (φ q).1 ((d q).1 x))
    (h0 : 0 < t → Function.Surjective (map (d 0).1 (LinearMap.id : H →ₗ[A] H)))
    (hex : ∀ q, q + 1 < t → Function.Exact (map (d (q + 1)).1 (LinearMap.id : H →ₗ[A] H))
      (map (d q).1 LinearMap.id)) : S.IsExactBelow H := by
  have hc : ∀ q, q < t → ∀ z, map (S.d q).1 (LinearMap.id : H →ₗ[A] H)
      (map (φ (q + 1)).1 LinearMap.id z) = map (φ q).1 LinearMap.id (map (d q).1 LinearMap.id z) :=
    fun q hq z => by rw [map_id_map_id, map_id_map_id,
      show (S.d q).1 ∘ₗ (φ (q + 1)).1 = (φ q).1 ∘ₗ (d q).1 from LinearMap.ext (hcomm q hq)]
  refine ⟨fun ht z => ?_, fun q hq z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := map_surjective (g := (LinearMap.id : H →ₗ[A] H)) (hsur 0 ht.le)
      Function.surjective_id z
    obtain ⟨w, rfl⟩ := h0 ht y
    exact ⟨map (φ 1).1 LinearMap.id w, hc 0 ht w⟩
  · obtain ⟨y, rfl⟩ := map_surjective (g := (LinearMap.id : H →ₗ[A] H)) (hsur (q + 1) hq.le)
      Function.surjective_id z
    rw [hc q (by omega)] at hz
    obtain ⟨w, rfl⟩ := (hex q hq y).1 (injective_map_of_bijective
      ⟨hinj q (by omega), hsur q (by omega)⟩ (hz.trans (map_zero _).symm))
    exact ⟨map (φ (q + 2)).1 LinearMap.id w, hc (q + 1) hq w⟩
  · rintro ⟨w, rfl⟩
    rw [map_id_map_id, show (S.d q).1 ∘ₗ (S.d (q + 1)).1 = 0 from LinearMap.ext (S.d_d q)]
    exact map_zero_id w

/-- The cycles at the cut come from those of the sequence. -/
theorem map_mem_cycles_iff {q : ℕ} (hφ : Function.Bijective (φ q).1)
    (hcomm : ∀ x, (S.d q).1 ((φ (q + 1)).1 x) = (φ q).1 ((d q).1 x))
    (z : BalancedTensorProduct A (T (q + 1)) H) :
    map (φ (q + 1)).1 LinearMap.id z ∈ S.cycles H (q + 1) ↔
      map (d q).1 (LinearMap.id : H →ₗ[A] H) z = 0 := by
  show map (S.d q).1 LinearMap.id (map (φ (q + 1)).1 LinearMap.id z) = 0 ↔ _
  rw [map_id_map_id, show (S.d q).1 ∘ₗ (φ (q + 1)).1 = (φ q).1 ∘ₗ (d q).1 from LinearMap.ext hcomm,
    ← map_id_map_id, map_eq_zero_iff _ (injective_map_of_bijective hφ)]

/-- The cycles at the cut are the image of those of the sequence. -/
theorem image_eq_cycles (hsur : ∀ q, q ≤ t → Function.Surjective (φ q).1)
    (hinj : ∀ q, q < t → Function.Injective (φ q).1)
    (hcomm : ∀ q, q < t → ∀ x, (S.d q).1 ((φ (q + 1)).1 x) = (φ q).1 ((d q).1 x))
    (Z : Set (BalancedTensorProduct A (T t) H)) (hZ : t = 0 → ∀ z, z ∈ Z)
    (hZ' : ∀ q (h : t = q + 1) (z : BalancedTensorProduct A (T (q + 1)) H),
      h ▸ z ∈ Z ↔ map (d q).1 (LinearMap.id : H →ₗ[A] H) z = 0) :
    map (φ t).1 (LinearMap.id : H →ₗ[A] H) '' Z = S.cycles H t := by
  rcases t with _ | q
  · exact Set.eq_univ_of_forall fun z =>
      ((map_surjective (g := (LinearMap.id : H →ₗ[A] H)) (hsur 0 le_rfl)
        Function.surjective_id z).imp fun w hw => ⟨hZ rfl w, hw⟩)
  · have hb : Function.Bijective (φ q).1 := ⟨hinj q q.lt_succ_self, hsur q q.le_succ⟩
    have hc := map_mem_cycles_iff (H := H) S hb (hcomm q q.lt_succ_self)
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hc w).2 ((hZ' q rfl w).1 hw)
    · obtain ⟨w, rfl⟩ := map_surjective (g := (LinearMap.id : H →ₗ[A] H)) (hsur (q + 1) le_rfl)
        Function.surjective_id z
      exact ⟨w, (hZ' q rfl w).2 ((hc w).1 hz), rfl⟩

end Comparison

/-- Isomorphic objects of the derived category have isomorphic cohomology. -/
theorem nonempty_homology_iso_of_Q_iso {X Y : Cplx C Q D ls ν}
    (e : (scaledQuasiIso C Q D ls ν).Q.obj X ≅ (scaledQuasiIso C Q D ls ν).Q.obj Y) (i : ℤ) :
    Nonempty (X.obj.homology i ≅ Y.obj.homology i) := by
  let H := (scaledComplexes C Q D ls ν).ι ⋙ homologyFunctor (Mod C Q D ls ν) (ComplexShape.up ℤ) i
  have hH : (scaledQuasiIso C Q D ls ν).IsInvertedBy H := fun K₁ K₂ φ hφ => by
    have : QuasiIso φ.hom := (scaledQuasiIso_iff C Q D ls ν φ).1 hφ
    exact (inferInstance : IsIso (homologyMap φ.hom i))
  exact ⟨(Localization.Construction.lift H hH).mapIso e⟩

/-- The cohomology of a complex in one degree, on elements: the cycles and their classes. -/
theorem exists_cycles_presentation (G : CochainComplex (Mod C Q D ls ν) ℤ) {i j m : ℤ}
    (hij : (ComplexShape.up ℤ).prev j = i) (hjm : (ComplexShape.up ℤ).next j = m)
    {N : Mod C Q D ls ν} (v : G.homology j ≅ N) :
    ∃ (Z : Mod C Q D ls ν) (ι : Z ⟶ G.X j) (ψ : Z ⟶ N), Function.Injective ι.hom.1 ∧
      Function.Surjective ψ.hom.1 ∧ Function.Exact ι.hom.1 (G.d j m).hom.1 ∧
      ∀ y, ψ.hom.1 y = 0 ↔ ι.hom.1 y ∈ Set.range (G.d i j).hom.1 := by
  have hι : Function.Injective (G.iCycles j).hom.1 := by
    have := preservesHomology_forget C Q D ls ν
    have := (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
      ν).preservesFiniteLimits_of_preservesHomology
    exact (ModuleCat.mono_iff_injective _).1
      ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).map_mono
        (G.iCycles j))
  have : Epi (G.homologyπ j ≫ v.hom) := epi_comp _ _
  refine ⟨G.cycles j, G.iCycles j, G.homologyπ j ≫ v.hom, hι, surjective_of_epi_finite _,
    exact_hom_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (G.iCycles_d j m)) (G.cyclesIsKernel j m hjm)), fun y => ?_⟩
  have h1 := exact_hom_of_exact (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (G.toCycles_comp_homologyπ i j)) (G.homologyIsCokernel i j hij))
  have h2 : ∀ x, (G.iCycles j).hom.1 ((G.toCycles i j).hom.1 x) = (G.d i j).hom.1 x := fun x =>
    congrArg (fun m : G.X i ⟶ G.X j => m.hom.1 x) (G.toCycles_i i j)
  have hv : Function.Injective v.hom.hom.1 := Function.LeftInverse.injective
    (g := v.inv.hom.1) fun x =>
      congrArg (fun m : G.homology j ⟶ G.homology j => m.hom.1 x) v.hom_inv_id
  show v.hom.hom.1 ((G.homologyπ j).hom.1 y) = 0 ↔ _
  refine (map_eq_zero_iff _ hv).trans ((h1 y).trans
    ⟨fun ⟨x, hx⟩ => ⟨x, (h2 x).symm.trans (congrArg _ hx)⟩,
      fun ⟨x, hx⟩ => ⟨x, hι ((h2 x).trans hx)⟩⟩)

/-- A resolution of a module in degree `0`, on elements. -/
theorem exists_augmentation_of_resolution {R : Cplx C Q D ls ν} {M : Mod C Q D ls ν}
    (ε : R ⟶ moduleAt 0 M) (hε : QuasiIso ε.hom) (hzero : ∀ i, 0 < i → IsZero (R.obj.X i)) :
    ∃ e : R.obj.X (0 - ((0 : ℕ) : ℤ)) ⟶ M, Function.Surjective e.hom.1 ∧
      Function.Exact (R.obj.d (0 - ((0 + 1 : ℕ) : ℤ)) (0 - ((0 : ℕ) : ℤ))).hom.1 e.hom.1 ∧
      ∀ q : ℕ, Function.Exact
        (R.obj.d (0 - ((q + 1 + 1 : ℕ) : ℤ)) (0 - ((q + 1 : ℕ) : ℤ))).hom.1
        (R.obj.d (0 - ((q + 1 : ℕ) : ℤ)) (0 - (q : ℤ))).hom.1 := by
  have hd : ∀ q : ℕ, Function.Exact
      (R.obj.d (0 - ((q + 1 + 1 : ℕ) : ℤ)) (0 - ((q + 1 : ℕ) : ℤ))).hom.1
      (R.obj.d (0 - ((q + 1 : ℕ) : ℤ)) (0 - (q : ℤ))).hom.1 := fun q => by
    have h : R.obj.ExactAt (0 - ((q + 1 : ℕ) : ℤ)) := by
      rw [← quasiIsoAt_iff_exactAt' ε.hom _
        (exactAt_single_obj (ComplexShape.up ℤ) 0 M _ (by omega))]
      exact hε.quasiIsoAt _
    exact exact_hom_of_exact ((exactAt_iff' _ (0 - ((q + 1 + 1 : ℕ) : ℤ)) _ (0 - (q : ℤ))
      (by simp; omega) (by simp)).1 h)
  have hg : R.obj.d (0 - ((0 : ℕ) : ℤ)) 1 = 0 := (hzero 1 (by omega)).eq_of_tgt _ _
  have hq := (quasiIsoAt_iff' ε.hom (0 - ((0 + 1 : ℕ) : ℤ)) (0 - ((0 : ℕ) : ℤ)) 1
    (by simp) (by simp)).1 (hε.quasiIsoAt _)
  obtain ⟨hex, hepi⟩ := (ShortComplex.quasiIso_iff_of_zeros'
    ((shortComplexFunctor' (Mod C Q D ls ν) (ComplexShape.up ℤ) (0 - ((0 + 1 : ℕ) : ℤ))
      (0 - ((0 : ℕ) : ℤ)) 1).map ε.hom)
    hg (single_obj_d (ComplexShape.up ℤ) 0 M _ _)
      (single_obj_d (ComplexShape.up ℤ) 0 M _ _)).1 hq
  have : Epi (ε.hom.f (0 - ((0 : ℕ) : ℤ))) := hepi
  let s := singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M (0 - ((0 : ℕ) : ℤ)) (by simp)
  have hs : Function.Injective s.hom.hom.1 := Function.LeftInverse.injective
    (g := s.inv.hom.1) fun x => congrArg (fun m => m.hom.1 x) s.hom_inv_id
  exact ⟨ε.hom.f _ ≫ s.hom, surjective_of_epi_finite _,
    fun x => (map_eq_zero_iff _ hs).trans (exact_hom_of_exact hex x), hd⟩

section Tensor

open RightGradedModuleCat.GradedBimodule (tensorMap tensorMap_rightAct tensorMap_mem rightAct
  tensorDeg)

variable (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]

/-- Exactness of tensored modules of blocks, on balanced tensor products. -/
theorem exact_map_of_exact_tensorWith {X Y Z : Mod C Q D ls ν} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Function.Exact ((tensorWith P).map f).hom.1 ((tensorWith P).map g).hom.1) :
    Function.Exact (map (asRightLinear f) (LinearMap.id : P.carrier →ₗ[_] P.carrier))
      (map (asRightLinear g) LinearMap.id) := fun x =>
  ⟨fun hx => ((h x).1 ((tensorWith_map_apply P g x).trans hx)).imp fun y hy =>
      (tensorWith_map_apply P f y).symm.trans hy,
    fun ⟨y, hy⟩ => (tensorWith_map_apply P g x).symm.trans
      ((h x).2 ⟨y, (tensorWith_map_apply P f y).trans hy⟩)⟩

/-- A presentation of a shifted module by cycles of a tensor product, mapped onto a further
tensor product, gives an additive map that commutes with the right action and shifts degrees. -/
theorem exists_addMonoidHom_of_presentation {M' Z : Mod C Q D ls' ν'} {X : Mod C Q D ls ν}
    {S : RightGradedModuleCat (grading C Q D ls ν) ℤ} (φ : asRightModule X ⟶ S) (a : ℤ)
    (ι : Z ⟶ (tensorWith P).obj X) (ψ : Z ⟶ (gradingShift C Q D ls' ν' (-a)).obj M')
    (hψ : Function.Surjective ψ.hom.1)
    (hker : ∀ y, tensorMap P φ (ι.hom.1 y) = 0 ↔ ψ.hom.1 y = 0) :
    ∃ f : (asRightModule M').carrier →+
        BalancedTensorProduct (TensorProductAlgebra Q ls ν) S P.carrier,
      Function.Injective f ∧ Set.range f = Set.range (fun y => tensorMap P φ (ι.hom.1 y)) ∧
      (∀ (b : (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ) (x : asRightModule M'),
        f (b • x) = rightAct b (f x)) ∧
      ∀ z, ∀ x ∈ (asRightModule M').deg z, f x ∈ tensorDeg P S (z - a) := by
  let g : Z.obj →+ BalancedTensorProduct (TensorProductAlgebra Q ls ν) S P.carrier :=
    (tensorMap P φ).comp ι.hom.1.toAddMonoidHom
  let π : Z.obj →+ (asRightModule M').carrier := ψ.hom.1.toAddMonoidHom
  let f := π.liftOfSurjective hψ ⟨g, fun y (hy : π y = 0) => (hker y).2 hy⟩
  have hf : ∀ y, f (π y) = g y := π.liftOfRightInverse_comp_apply _ _ _
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun x hx => ?_, Set.ext fun w => ?_,
    fun b x => ?_, fun z x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hψ x
    exact (hker y).1 ((hf y).symm.trans hx)
  · exact ⟨fun ⟨x, hx⟩ => (hψ x).imp fun y (hy : π y = x) => by rw [← hx, ← hy, hf]; rfl,
      fun ⟨y, hy⟩ => ⟨π y, (hf y).trans hy⟩⟩
  · obtain ⟨y, rfl⟩ := hψ x
    let c := AlgHom.opComm (TensorProductAlgebra.flipHom Q ls') b
    have hb : TensorProductAlgebra.flipHom Q ls' c = b :=
      (congrArg op (TensorProductAlgebra.flip_flip Q ls' (unop b))).trans (op_unop b)
    have h1 : π (c • y) = b • π y := map_smul ψ.hom.1 c y
    show f (b • π y) = rightAct b (f (π y))
    rw [← h1, hf, hf]
    exact (congrArg (tensorMap P φ) (map_smul ι.hom.1 c y)).trans
      ((tensorMap_rightAct P φ (TensorProductAlgebra.flipHom Q ls' c) (ι.hom.1 y)).trans
        (congrArg (fun e => rightAct e (g y)) hb))
  · obtain ⟨y, rfl⟩ := hψ x
    have hx' : ψ.hom.1 y ∈ ((gradingShift C Q D ls' ν' (-a)).obj M').obj.deg (z - a) := by
      show ψ.hom.1 y ∈ M'.obj.deg (z - a - -a)
      rw [sub_neg_eq_add, sub_add_cancel]
      exact hx
    have h1 : π (GradedModule.component Z.obj.isInternal (z - a) y) = π y :=
      (GradedModuleCatB.map_component ψ.hom (z - a) y).trans
        (GradedModule.component_of_mem _ hx')
    show f (π y) ∈ _
    rw [← h1, hf]
    exact tensorMap_mem P φ (z - a) (ι.hom.2 _ _ (GradedModule.component_mem _ (z - a) y))

end Tensor

open RightGradedModuleCat.GradedBimodule (tensorMap rightAct tensorDeg)

/-- **The cut resolution of a value in one degree.** If the derived tensor product of `M` with
`P` is the nonzero module `M'` with degrees lowered by `a` in cohomological degree `-t`, then
`0 ≤ t`, and `M` has a resolution cut at `t` whose last term has no higher `Tor` against `P`,
that stays exact below `t` after tensoring, and whose cycles at `t` are `M'` as right modules. -/
theorem exists_truncated_of_value
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) (hres : HasUpperResolutions C Q D ls ν) {M : Mod C Q D ls ν}
    {M' : Mod C Q D ls' ν'} (hM' : ¬ IsZero M') {a t : ℤ}
    (e : K.obj ((scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 M)) ≅
      (shift C Q D ls' ν' a t).obj ((scaledQuasiIso C Q D ls' ν').Q.obj (moduleAt 0 M'))) :
    ∃ n : ℕ, (n : ℤ) = t ∧ ∃ R : RightCutResolution (asRightModule M) n,
      (∀ q, ∃ X : Mod C Q D ls ν, R.term q = asRightModule X) ∧
      IsTorAcyclic (TensorProductAlgebra Q ls ν) (R.term n) P.carrier ∧
      R.IsExactBelow P.carrier ∧
      ∃ f : (asRightModule M').carrier →+
          BalancedTensorProduct (TensorProductAlgebra Q ls ν) (R.term n) P.carrier,
        Function.Injective f ∧ Set.range f = R.cycles P.carrier n ∧
        (∀ (b : (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ) (x : asRightModule M'),
          f (b • x) = rightAct b (f x)) ∧
        ∀ z, ∀ x ∈ (asRightModule M').deg z, f x ∈ tensorDeg P (R.term n) (z - a) := by
  obtain ⟨_, α, hα⟩ := hK
  obtain ⟨R, ε, hR, hε, hzero⟩ := exists_resolution_moduleAt hres 0 M
  have := Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) ε
    ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  have := isIso_counit_app hres α R hR
  obtain ⟨M'', ⟨u⟩, ⟨es⟩⟩ := exists_shift_moduleAt_iso 0 a t M'
  let FR := ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj R).obj
  have hhom : ∀ i, Nonempty (FR.homology i ≅ (moduleAt (0 - t) M'').obj.homology i) :=
    nonempty_homology_iso_of_Q_iso ((asIso (α.app R)).symm ≪≫
      K.mapIso (asIso ((scaledQuasiIso C Q D ls ν).Q.map ε)) ≪≫ e ≪≫
      (scaledQuasiIso C Q D ls' ν').Q.mapIso es)
  obtain ⟨v₀⟩ := hhom (0 - t)
  let v : FR.homology (0 - t) ≅ (gradingShift C Q D ls' ν' (-a)).obj M' :=
    v₀ ≪≫ singleObjHomologySelfIso (ComplexShape.up ℤ) (0 - t) M'' ≪≫ u.symm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = t := by
    refine ⟨t.toNat, Int.toNat_of_nonneg (not_lt.1 fun ht => hM' ?_)⟩
    have hX : IsZero (FR.X (0 - t)) := (tensorWith P).map_isZero (hzero (0 - t) (by omega))
    have hH : IsZero ((gradingShift C Q D ls' ν' (-a)).obj M') :=
      (ShortComplex.isZero_homology_of_isZero_X₂ _ hX).of_iso v.symm
    exact (IsZero.iff_id_eq_zero _).2 ((gradingShift C Q D ls' ν' (-a)).map_injective
      (hH.eq_of_src _ _))
  have hexact : ∀ j i m, (ComplexShape.up ℤ).prev j = i → (ComplexShape.up ℤ).next j = m →
      j ≠ 0 - (n : ℤ) → Function.Exact (FR.d i j).hom.1 (FR.d j m).hom.1 := fun j i m hi hm hj =>
    exact_hom_of_exact ((exactAt_iff' FR i j m hi hm).1 <| by
      obtain ⟨w⟩ := hhom j
      exact (exactAt_iff_isZero_homology _ _).2
        ((isZero_single_obj_homology (ComplexShape.up ℤ) (0 - (n : ℤ)) M'' j hj).of_iso w))
  -- the resolution on elements
  let T : ℕ → Mod C Q D ls ν := fun q => R.obj.X (0 - (q : ℤ))
  let d : ∀ q, T (q + 1) ⟶ T q := fun q => R.obj.d (0 - ((q + 1 : ℕ) : ℤ)) (0 - (q : ℤ))
  obtain ⟨e₀, he₀, hex₀, hd⟩ := exists_augmentation_of_resolution ε hε hzero
  obtain ⟨S, φ, hX, -, hsur, hinj, hcomm, hlast⟩ := exists_rightCutResolution n M T d e₀
    he₀ hex₀ hd fun q => hR _
  -- the resolution after tensoring
  have hF : ∀ q, q + 1 ≠ n → Function.Exact
      (map (asRightLinear (d (q + 1))) (LinearMap.id : P.carrier →ₗ[_] P.carrier))
      (map (asRightLinear (d q)) LinearMap.id) := fun q hq =>
    exact_map_of_exact_tensorWith P (hexact _ _ _ (by simp; omega) (by simp) (by omega))
  have hF₀ : 0 < n → Function.Surjective
      (map (asRightLinear (d 0)) (LinearMap.id : P.carrier →ₗ[_] P.carrier)) := fun hn y => by
    obtain ⟨w, hw⟩ := (hexact (0 - ((0 : ℕ) : ℤ)) (0 - ((0 + 1 : ℕ) : ℤ)) 1 (by simp) (by simp)
      (by omega) y).1 (congrArg (fun m : FR.X (0 - ((0 : ℕ) : ℤ)) ⟶ FR.X 1 => m.hom.1 y)
        (((tensorWith P).map_isZero (hzero 1 (by omega))).eq_of_tgt (FR.d _ 1) 0))
    exact ⟨w, (tensorWith_map_apply P (d 0) w).symm.trans hw⟩
  have htor : IsTorAcyclic (TensorProductAlgebra Q ls ν) (S.term n) P.carrier :=
    isTorAcyclic_of_resolution (T := fun j => asRightModule (T (n + j))) (φ n).1
      (fun j => asRightLinear (d (n + j))) (hsur n le_rfl) hlast (fun j => hd (n + j))
      (fun j => projective_asRightModule (hR _)) (fun j => hF (n + j) (by omega))
  have hbelow : S.IsExactBelow P.carrier :=
    isExactBelow_of_comparison S (T := fun q => asRightModule (T q))
      (d := fun q => asRightHom (d q)) (φ := φ) hsur hinj hcomm hF₀
      (fun q hq => hF q (by omega))
  refine ⟨n, rfl, S, hX, htor, hbelow, ?_⟩
  -- the cycles at the cut
  obtain ⟨Z, ι, ψ, -, hψ, hι, hclass⟩ := exists_cycles_presentation FR
    (i := 0 - ((n + 1 : ℕ) : ℤ)) (j := 0 - (n : ℤ)) (m := 0 - (n : ℤ) + 1) (by simp; omega)
    (by simp) v
  have hker : ∀ y, tensorMap P (φ n) (ι.hom.1 y) = 0 ↔ ψ.hom.1 y = 0 := fun y => by
    refine Iff.trans ?_ (hclass y).symm
    refine (iff_of_eq (congrArg (· = 0) (tensorMap_eq_map (G := P) (φ n) (ι.hom.1 y)))).trans ?_
    refine (exact_map_left hlast (hsur n le_rfl) _).trans ?_
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (tensorWith_map_apply P (d n) x).trans hx⟩,
      fun ⟨x, hx⟩ => ⟨x, (tensorWith_map_apply P (d n) x).symm.trans hx⟩⟩
  obtain ⟨f, hf, hrange, hact, hdeg⟩ :=
    exists_addMonoidHom_of_presentation P (φ n) a ι ψ hψ hker
  refine ⟨f, hf, (hrange.trans ?_).trans (image_eq_cycles (H := P.carrier) S
    (T := fun q => asRightModule (T q)) (d := fun q => asRightHom (d q)) (φ := φ) hsur hinj hcomm
    (Set.range ι.hom.1) ?_ ?_), hact, hdeg⟩
  · exact Set.ext fun z =>
      ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, (tensorMap_eq_map (G := P) (φ n) _).symm.trans hy⟩,
        fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, (tensorMap_eq_map (G := P) (φ n) _).trans hy⟩⟩
  · rintro rfl w
    exact (hι w).1 (congrArg (fun m : FR.X _ ⟶ FR.X _ => m.hom.1 w)
      (((tensorWith P).map_isZero (hzero _ (by omega))).eq_of_tgt (FR.d _ _) 0))
  · rintro q rfl w
    have h : (0 : ℤ) - ((q + 1 : ℕ) : ℤ) + 1 = 0 - (q : ℤ) := by omega
    rw [h] at hι
    exact ((hι w).symm.trans (iff_of_eq (congrArg (· = 0) (tensorWith_map_apply P (d q) w))))

end FloerLinks.Webster

end
