import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedAdditive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle

/-!
# Bundles of the general linear group of rank two

For `GL₂` with its diagonal torus `T` and upper triangular subgroup `B` a `T`-torsor is a pair of
lines, a `B`-torsor is a vector bundle of rank two with a line in it, and a `GL₂`-torsor is a vector
bundle of rank two. The maps between the stacks of bundles are read off on these.

## Main results

* `FurtherNotions.BorelBundle.nonempty_biprod_iso_torusToGroup`: `Bun_T → Bun_G` takes a pair of lines
  to their direct sum.
* `FurtherNotions.BorelBundle.exists_shortExact_borelToTorus`: `Bun_B → Bun_T` takes a bundle with a
  line in it to the line and the quotient by it.
* `FurtherNotions.BorelBundle.exists_shortExact_fixedTorusToGroup`: the bundles in the image of
  `Bun_{N,F} → Bun_G` are extensions of the second line of `F` by the first.
-/

noncomputable section

open AlgebraicGeometry.SchemeTorsor HopfPoint AddMonoidAlgebra HopfAlgebra.GLTwoBorelTorus
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
open scoped MonObj TensorProduct

/-- A short exact sequence along isomorphisms of its objects. -/
theorem CategoryTheory.ShortComplex.ShortExact.exists_of_iso {A : Type*} [Category A]
    [HasZeroMorphisms A] {S : ShortComplex A} (hS : S.ShortExact) {X Y Z : A} (e₁ : S.X₁ ≅ X)
    (e₂ : S.X₂ ≅ Y) (e₃ : S.X₃ ≅ Z) :
    ∃ (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact :=
  ⟨e₁.inv ≫ S.f ≫ e₂.hom, e₂.inv ≫ S.g ≫ e₃.hom, by simp, ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e₁ e₂ e₃ (by simp) (by simp)) hS⟩

namespace FurtherNotions.BorelBundle

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver Abelian.hasFiniteBiproducts

section Representation

variable (k : Type) [Field k]

/-- The entries of the generic matrix are the coefficients of a representation. -/
theorem isComatrix_x :
    FDComod.IsComatrix (k := k) fun i j => (1 : k) ⊗ₜ[k] (GLTwo.x i j : GLTwo k) :=
  ⟨fun i j => GLTwo.comul_one_tmul_x i j, fun i j => by
    rw [TensorProduct.counit_tmul, GLTwo.counit_x]
    split_ifs <;> simp⟩

/-- The standard representation of `GL₂`. -/
abbrev standardTwo : FDComod k (G k) :=
  FDComod.ofMatrix _ (isComatrix_x k)

variable {k} {B : Type} [CommRing B] [HopfAlgebra k B] (π : G k →ₐc[k] B)

/-- The coaction of a group with a homomorphism to `GL₂` on the basis vectors. -/
theorem standardTwo_coact_single (j : Fin 2) :
    ((standardTwo k).restrict π.toCoalgHom).coact (Pi.single j (1 : k) : Fin 2 → k) =
      ∑ i, (Pi.single i (1 : k) : Fin 2 → k) ⊗ₜ[k] π ((1 : k) ⊗ₜ[k] GLTwo.x i j) := by
  have h := congrArg (π.toCoalgHom.toLinearMap.lTensor (Fin 2 → k))
    (FDComod.ofMatrix_coact_single _ (isComatrix_x k) j)
  rw [map_sum] at h
  exact h

variable {π} {L L' : FDComod k B} {g g' : B} (f : L ≃ₗ[k] k) (hf : ∀ v, L.coact v = v ⊗ₜ g)
  (f' : L' ≃ₗ[k] k) (hf' : ∀ v, L'.coact v = v ⊗ₜ g') (i : Fin 2)

/-- The line spanned by a basis vector that a group scales. -/
def lineIn (h : ∀ j, π ((1 : k) ⊗ₜ[k] GLTwo.x j i) = if j = i then g else 0) :
    L ⟶ (standardTwo k).restrict π.toCoalgHom :=
  FDComod.ofHom (LinearMap.toSpanSingleton k (Fin 2 → k) (Pi.single i 1) ∘ₗ f.toLinearMap) <| by
    have hi := standardTwo_coact_single π i
    simp only [h, TensorProduct.tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hi
    refine LinearMap.ext fun v => ?_
    exact ((((standardTwo k).restrict π.toCoalgHom).coact.map_smul (f v) _).trans
      (congrArg (f v • ·) hi)).trans (congrArg (LinearMap.rTensor B
        (LinearMap.toSpanSingleton k (Fin 2 → k) (Pi.single i 1) ∘ₗ f.toLinearMap)) (hf v)).symm

/-- The line on which a group scales a coordinate. -/
def lineOut (h : ∀ j, π ((1 : k) ⊗ₜ[k] GLTwo.x i j) = if j = i then g else 0) :
    (standardTwo k).restrict π.toCoalgHom ⟶ L :=
  FDComod.ofHom (f.symm.toLinearMap ∘ₗ LinearMap.proj (φ := fun _ : Fin 2 => k) i) <| by
    refine (Pi.basisFun k (Fin 2)).ext fun j => ?_
    have hj : LinearMap.rTensor B (f.symm.toLinearMap ∘ₗ LinearMap.proj (φ := fun _ : Fin 2 => k) i)
        (((standardTwo k).restrict π.toCoalgHom).coact (Pi.single j (1 : k) : Fin 2 → k)) =
        f.symm ((Pi.single j (1 : k) : Fin 2 → k) i) ⊗ₜ g := by
      rw [standardTwo_coact_single, map_sum, Finset.sum_eq_single i]
      · rw [LinearMap.rTensor_tmul, h]
        by_cases hji : j = i
        · subst hji
          simp
        · simp [hji, Ne.symm hji]
      · intro l _ hl
        rw [LinearMap.rTensor_tmul]
        simp [Ne.symm hl]
      · simp
    rw [Pi.basisFun_apply]
    exact (hf _).trans hj.symm

/-- The line spanned by the first basis vector and the quotient by it. -/
theorem shortExact_line (h : ∀ j, π ((1 : k) ⊗ₜ[k] GLTwo.x j 0) = if j = 0 then g else 0)
    (h' : ∀ j, π ((1 : k) ⊗ₜ[k] GLTwo.x 1 j) = if j = 1 then g' else 0) :
    ∃ w : lineIn f hf 0 h ≫ lineOut f' hf' 1 h' = 0,
      (ShortComplex.mk (lineIn f hf 0 h) (lineOut f' hf' 1 h') w).ShortExact := by
  have h₁ (v) : FDComod.Hom.toLinearMap (lineIn f hf 0 h) v = (f v • Pi.single 0 1 : Fin 2 → k) :=
    rfl
  have h₂ (v : Fin 2 → k) : FDComod.Hom.toLinearMap (lineOut f' hf' 1 h') v = f'.symm (v 1) :=
    rfl
  have w : lineIn f hf 0 h ≫ lineOut f' hf' 1 h' = 0 :=
    FDComod.hom_ext (LinearMap.ext fun v =>
      (h₂ _).trans ((congrArg f'.symm
        (show (f v • Pi.single 0 1 : Fin 2 → k) 1 = 0 by simp)).trans (map_zero f'.symm)))
  refine ⟨w, FDComod.shortExact_of_range_eq_ker _ _ w ?_ ?_ ?_⟩
  · intro v v' hv
    rw [h₁, h₁] at hv
    exact f.injective (by simpa using congrFun hv 0)
  · exact fun v => ⟨(Pi.single 1 (f' v) : Fin 2 → k), (h₂ _).trans (by simp)⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap w) v
    · intro (v : Fin 2 → k) hv
      have hv : v 1 = 0 := (LinearEquiv.map_eq_zero_iff f'.symm).1 hv
      refine ⟨f.symm (v 0), (h₁ _).trans ?_⟩
      funext i
      fin_cases i
      · simp
      · simpa using hv.symm

end Representation

section Associated

variable {k : Type} [Field k] {H H' : Type} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {C Y Y' : Over (Spec (CommRingCat.of k))}

/-- The bundle of a representation at an induced bundle is that of its restriction. -/
theorem nonempty_iso_inducedBundle [Algebra.FiniteType k H] (π : H →ₐc[k] H')
    {p : (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))} [IsMonHom p]
    (hp : algHomEquivSpec (π : H →ₐ[k] H') = p)
    (a : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))) (V : FDComod k H) :
    Nonempty (a.torsor.associatedBundle (V.restrict π.toCoalgHom) ≅
      ((StatementNotions.inducedBundle C p).obj a).torsor.associatedBundle V) := by
  subst hp
  obtain ⟨e⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong π a.torsor V
  exact ⟨e.symm⟩

/-- The bundle of a representation commutes with inverse images of torsors. -/
theorem nonempty_pullback_associatedBundle_iso
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    {f : Y' ⟶ Y} (m : SchemeTorsor.MapOver f Q P) (V : FDComod k H) :
    Nonempty ((Scheme.Modules.pullback f.left).obj (P.associatedBundle V) ≅
      Q.associatedBundle V) := by
  have := isIso_comparison f.left (Over.w f) m.hom.left
    (congrArg CommaMorphism.left m.isPullback.w) (schemeAct_comp_mapOver m) V
    P.isTorsorAction Q.isTorsorAction
  exact ⟨@asIso _ _ _ _ _ this⟩

end Associated

variable {k : Type} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}

/-- The inclusion of the torus on functions. -/
theorem algHomEquivSpec_torus {H X : Type} [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) :
    algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X) =
      P.torusInclusion ≫ P.borelInclusion :=
  algHomEquivSpec_comp (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X)
    (Ideal.Quotient.mkₐ k P.borel)

/-- **The map `Bun_T → Bun_G` for `GL₂`** takes a pair of lines to their direct sum. -/
theorem nonempty_biprod_iso_torusToGroup (a : Bun C (glTwo k).torusGroup) :
    Nonempty (a.torsor.associatedBundle (FDComod.character k ((1, 0) : ℤ × ℤ)) ⊞
        a.torsor.associatedBundle (FDComod.character k ((0, 1) : ℤ × ℤ)) ≅
      ((torusToGroup (glTwo k) C).obj a).torsor.associatedBundle (standardTwo k)) := by
  obtain ⟨u⟩ := nonempty_iso_inducedBundle (glTwo k).torus
    (p := (glTwo k).torusInclusion ≫ (glTwo k).borelInclusion) (algHomEquivSpec_torus _) a
    (standardTwo k)
  have hc (i j : Fin 2) : (glTwo k).torus ((1 : k) ⊗ₜ[k] GLTwo.x i j) =
      if i = j then single (e i) 1 else 0 := diagAlgHom_x k i j
  have h (i j : Fin 2) : (glTwo k).torus ((1 : k) ⊗ₜ[k] GLTwo.x j i) =
      if j = i then single (e i) 1 else 0 := by
    rw [hc]
    split_ifs with h
    · rw [h]
    · rfl
  have h' (i j : Fin 2) : (glTwo k).torus ((1 : k) ⊗ₜ[k] GLTwo.x i j) =
      if j = i then single (e i) 1 else 0 := by
    rw [hc]
    simp only [eq_comm]
  let s (i : Fin 2) := lineIn (L := FDComod.character k (e i)) (LinearEquiv.refl k k)
    (fun _ => rfl) i (h i)
  let q (i : Fin 2) := lineOut (L := FDComod.character k (e i)) (LinearEquiv.refl k k)
    (fun _ => rfl) i (h' i)
  have hsq (i j : Fin 2) (c : k) : (c • Pi.single i 1 : Fin 2 → k) j = if j = i then c else 0 := by
    simp [Pi.single_apply]
  let w := SquareRoot.directSumIso (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
    a.torsor.schemeAct_proj (q 0) (q 1) (s 0) (s 1)
    (FDComod.hom_ext (LinearMap.ext fun c => hsq 0 0 c))
    (FDComod.hom_ext (LinearMap.ext fun c => hsq 0 1 c))
    (FDComod.hom_ext (LinearMap.ext fun c => hsq 1 0 c))
    (FDComod.hom_ext (LinearMap.ext fun c => hsq 1 1 c))
    (FDComod.hom_ext (LinearMap.ext fun (v : Fin 2 → k) =>
      show (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 : Fin 2 → k) = v by
        ext i
        fin_cases i <;> simp))
  exact ⟨w.symm ≪≫ u⟩

variable [CharZero k]

/-- The projection of the upper triangular matrices to the diagonal ones reads the diagonal. -/
theorem exists_torusProjection_glTwo (hG : IsReductive k (G k)) :
    ∃ r : AddMonoidAlgebra k (ℤ × ℤ) →ₐc[k] G k ⧸ (glTwo k).borel,
      algHomEquivSpec (r : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] G k ⧸ (glTwo k).borel) =
        torusProjection (glTwo k) hG ∧
      ∀ i, r (single (e i) 1) = Ideal.Quotient.mk _ ((1 : k) ⊗ₜ GLTwo.x i i) := by
  obtain ⟨hinj, r, hr⟩ := exists_retraction hG (glTwo k)
  refine ⟨r, (torusProjection_eq _ hr).symm, fun i => hinj ?_⟩
  rw [hr, BorelTorus.productHom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Bialgebra.Quotient.comul_mk, GLTwo.comul_one_tmul_x]
  have h₁ (j l : Fin 2) : BorelTorus.torusRestriction (glTwo k)
      (Ideal.Quotient.mk (glTwo k).borel ((1 : k) ⊗ₜ GLTwo.x j l)) = diagEntry k j l :=
    diagAlgHom_x k j l
  have h₂ : BorelTorus.radicalRestriction (glTwo k)
      (Ideal.Quotient.mk (glTwo k).borel ((1 : k) ⊗ₜ GLTwo.x i i)) = 1 := by
    refine Ideal.Quotient.eq.2 ?_
    rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by fin_cases i <;> simp))
  fin_cases i <;> simp_all [Fin.sum_univ_two, diagEntry]

/-- **The map `Bun_B → Bun_T` for `GL₂`** takes a vector bundle of rank two with a line in it to the
line and the quotient by it. -/
theorem exists_shortExact_borelToTorus (hG : IsReductive k (G k)) (b : Bun C (glTwo k).borelGroup) :
    ∃ (i : ((borelToTorus (glTwo k) C hG).obj b).torsor.associatedBundle
          (FDComod.character k ((1, 0) : ℤ × ℤ)) ⟶
        ((borelToGroup (glTwo k) C).obj b).torsor.associatedBundle (standardTwo k))
      (p : ((borelToGroup (glTwo k) C).obj b).torsor.associatedBundle (standardTwo k) ⟶
        ((borelToTorus (glTwo k) C hG).obj b).torsor.associatedBundle
          (FDComod.character k ((0, 1) : ℤ × ℤ)))
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  obtain ⟨r, hr, hx⟩ := exists_torusProjection_glTwo hG
  let m : G k →ₐc[k] G k ⧸ (glTwo k).borel := Bialgebra.Quotient.mkBialgHom (glTwo k).borel
  have h₁₀ : m ((1 : k) ⊗ₜ[k] GLTwo.x 1 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  have h (j : Fin 2) : m ((1 : k) ⊗ₜ[k] GLTwo.x j 0) = if j = 0 then r (single (e 0) 1) else 0 := by
    fin_cases j
    · exact (hx 0).symm
    · exact h₁₀
  have h' (j : Fin 2) :
      m ((1 : k) ⊗ₜ[k] GLTwo.x 1 j) = if j = 1 then r (single (e 1) 1) else 0 := by
    fin_cases j
    · exact h₁₀
    · exact (hx 1).symm
  obtain ⟨w, hw⟩ := shortExact_line (L := (FDComod.character k (e 0)).restrict r.toCoalgHom)
    (L' := (FDComod.character k (e 1)).restrict r.toCoalgHom) (LinearEquiv.refl k k) (fun _ => rfl)
    (LinearEquiv.refl k k) (fun _ => rfl) h h'
  obtain ⟨u₀⟩ := nonempty_iso_inducedBundle r hr b (FDComod.character k (e 0))
  obtain ⟨u₁⟩ := nonempty_iso_inducedBundle r hr b (FDComod.character k (e 1))
  obtain ⟨u⟩ := nonempty_iso_inducedBundle m (p := (glTwo k).borelInclusion) rfl b (standardTwo k)
  exact (Bun.shortExact_associatedBundle b _ hw).exists_of_iso u₀ u u₁

/-- **The map `Bun_{N,F} → Bun_G` for `GL₂`**: the vector bundle of an object is an extension of the
second line of `F` by the first. -/
theorem exists_shortExact_fixedTorusToGroup {F : SchemeTorsor (glTwo k).torusGroup C}
    (y : (glTwo k).BunFixedTorus C F) :
    ∃ (i : (Scheme.Modules.pullback (fst C y.bundle.base).left).obj
          (F.associatedBundle (FDComod.character k ((1, 0) : ℤ × ℤ))) ⟶
        ((fixedTorusToGroup (glTwo k) C F).obj y).torsor.associatedBundle (standardTwo k))
      (p : ((fixedTorusToGroup (glTwo k) C F).obj y).torsor.associatedBundle (standardTwo k) ⟶
        (Scheme.Modules.pullback (fst C y.bundle.base).left).obj
          (F.associatedBundle (FDComod.character k ((0, 1) : ℤ × ℤ))))
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  have hG := LanglandsSatake.isReductive_glTwo k
  obtain ⟨h₁, h₂⟩ := (inducesTorusTorsor_iff hG).1 y.induces
  obtain ⟨θ, -, hθ, ha⟩ := exists_factor h₁ h₂
  let m : SchemeTorsor.MapOver (fst C y.bundle.base)
      ((borelToTorus (glTwo k) C hG).obj y.bundle).torsor F :=
    ⟨θ, isPullback_of_equivariant _ hθ ha, ha⟩
  obtain ⟨u⟩ := nonempty_pullback_associatedBundle_iso m (FDComod.character k ((1, 0) : ℤ × ℤ))
  obtain ⟨v⟩ := nonempty_pullback_associatedBundle_iso m (FDComod.character k ((0, 1) : ℤ × ℤ))
  obtain ⟨i, p, w, h⟩ := exists_shortExact_borelToTorus hG y.bundle
  exact h.exists_of_iso u.symm (Iso.refl _) v.symm

end FurtherNotions.BorelBundle

end
