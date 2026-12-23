/-
The product formula for the characteristic polynomials of a space split into two symmetric halves.
-/
import Canon.Lemmas.FoxMilnor.SplitCharpoly
import Canon.Lemmas.SingularHomology.Basic

/-!
# A space split into two symmetric halves

Let a space `E` with a self-map `t` be the union of two open subsets `A` and `B` that `t`
preserves, and let a homeomorphism `r` of `E` that commutes with `t` carry `A` onto `B`.  Let a
path connected space `EY` with a self-map `s` be homotopy equivalent to `A ∩ B`, compatibly with
`s` and `t`, and suppose that the homology of `EY` of degree two vanishes.  Then, for
coefficients in a field and under the evident finiteness assumptions, the characteristic
polynomials `D`, `a`, `b` of the endomorphisms induced on `H₁(EY)`, `H₁(E)`, `H₂(E)` satisfy
`D * h² * a = b * g²` for two nonzero polynomials `g`, `h`: the characteristic polynomials of the
endomorphisms induced by `t` on `H₁(A)` and `H₂(A)`
(`FoxMilnor.exists_charpoly_mul_sq_mul_eq`).

This is the Mayer–Vietoris step of the proof of the Fox–Milnor theorem: `E` is the infinite
cyclic covering of the complement of the double of a slice disc, `t` its generating covering
transformation, `A` and `B` the two halves, `r` a lift of the reflection, and `EY` the infinite
cyclic covering of the knot complement.
-/

open CategoryTheory AlgebraicTopology SingularHomology Polynomial

namespace FoxMilnor

variable (k : Type) [Field k] {E EY : Type} [TopologicalSpace E] [TopologicalSpace EY]

/-- Two open subsets that cover a space form, with their intersection, a Mayer–Vietoris
square. -/
theorem isMayerVietorisSquare_of_isOpen {A B : Set E} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = Set.univ) :
    IsMayerVietorisSquare (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A))
      (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)) (subspaceι A) (subspaceι B) where
  w := rfl
  isEmbedding_fst := Topology.IsEmbedding.inclusion Set.inter_subset_left
  isEmbedding_left := Topology.IsEmbedding.subtypeVal
  isEmbedding_right := Topology.IsEmbedding.subtypeVal
  exists_of_eq := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain rfl : x = y := hxy
    exact ⟨⟨x, hx, hy⟩, rfl, rfl⟩
  cover := by
    change interior (Set.range (Subtype.val : A → E)) ∪
      interior (Set.range (Subtype.val : B → E)) = Set.univ
    rw [Subtype.range_coe, Subtype.range_coe, hA.interior_eq, hB.interior_eq, hAB]

/-- **The Mayer–Vietoris step of the Fox–Milnor theorem.**  Let `t` be a self-map of a space `E`
that preserves two open subsets `A` and `B` covering `E`, and `r` a homeomorphism of `E` that
commutes with `t` and carries `A` onto `B`.  Let `s` be a self-map of a path connected space
`EY` and `h` a homotopy equivalence from `EY` to `A ∩ B` that carries `s` to `t`.  Suppose that,
with coefficients in a field, the homology of `EY` vanishes in degree two and is finite
dimensional in degree one, and that the homology of `E` is finite dimensional in degrees one
and two.  Then there are nonzero polynomials `g` and `h'` such that the characteristic
polynomials of the endomorphisms induced by `s` on `H₁(EY)` and by `t` on `H₁(E)` and `H₂(E)`
satisfy `charpoly(s | H₁ EY) * h'² * charpoly(t | H₁ E) = charpoly(t | H₂ E) * g²`. -/
theorem exists_charpoly_mul_sq_mul_eq (t : C(E, E)) (s : C(EY, EY)) {A B : Set E}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ) (htA : ∀ e ∈ A, t e ∈ A)
    (htB : ∀ e ∈ B, t e ∈ B) (r : E ≃ₜ E) (hrt : ∀ e, r (t e) = t (r e)) (hrA : r '' A = B)
    [PathConnectedSpace EY] (h : ContinuousMap.HomotopyEquiv EY ↥(A ∩ B))
    (hs : ∀ y, ((h (s y) : ↥(A ∩ B)) : E) = t (h y))
    (hV : Subsingleton ((fieldHomology k 2).obj (TopCat.of EY)))
    [Module.Finite k ((fieldHomology k 1).obj (TopCat.of E))]
    [Module.Finite k ((fieldHomology k 2).obj (TopCat.of E))]
    [Module.Finite k ((fieldHomology k 1).obj (TopCat.of EY))] :
    ∃ g h' : k[X], g ≠ 0 ∧ h' ≠ 0 ∧
      ((fieldHomology k 1).map (TopCat.ofHom s)).hom.charpoly * (h' * h') *
          ((fieldHomology k 1).map (TopCat.ofHom t)).hom.charpoly =
        ((fieldHomology k 2).map (TopCat.ofHom t)).hom.charpoly * (g * g) := by
  subst hrA
  have sq := isMayerVietorisSquare_of_isOpen hA hB hAB
  -- the restrictions of `t`
  let tA : TopCat.of ↥A ⟶ TopCat.of ↥A := TopCat.ofHom
    ⟨fun x => ⟨t x, htA x x.2⟩, (t.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let tB : TopCat.of ↥(r '' A) ⟶ TopCat.of ↥(r '' A) := TopCat.ofHom
    ⟨fun x => ⟨t x, htB x x.2⟩, (t.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let tP : TopCat.of ↥(A ∩ r '' A) ⟶ TopCat.of ↥(A ∩ r '' A) := TopCat.ofHom
    ⟨fun x => ⟨t x, htA x x.2.1, htB x x.2.2⟩,
      (t.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the homotopy equivalence on homology
  let hP : TopCat.of EY ⟶ TopCat.of ↥(A ∩ r '' A) := TopCat.ofHom h.toFun
  have hiso : ∀ n, IsIso ((fieldHomology k n).map hP) := fun n =>
    (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of k k) n h).isIso_hom
  have hhP : hP ≫ tP = TopCat.ofHom s ≫ hP :=
    TopCat.hom_ext (ContinuousMap.ext fun y => Subtype.ext (hs y).symm)
  have h2 : Subsingleton ((fieldHomology k 2).obj (TopCat.of ↥(A ∩ r '' A))) :=
    (asIso ((fieldHomology k 2).map hP)).toLinearEquiv.symm.injective.subsingleton
  have hfinP : Module.Finite k ((fieldHomology k 1).obj (TopCat.of ↥(A ∩ r '' A))) :=
    Module.Finite.equiv (asIso ((fieldHomology k 1).map hP)).toLinearEquiv
  have h0 : Function.Injective ((fieldHomology k 0).map
      (subspaceInclusion (Set.inter_subset_left : A ∩ r '' A ⊆ A))).hom := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := (asIso ((fieldHomology k 0).map hP)).toLinearEquiv.surjective z
    have h1 : ((fieldHomology k 0).map (hP ≫ subspaceInclusion
        (Set.inter_subset_left : A ∩ r '' A ⊆ A))).hom y = 0 :=
      (fieldHomology_map_comp_apply k 0 _ _ y).trans hz
    have h3 := injective_fieldHomology_zero_map k
      ((ContinuousMap.inclusion (Set.inter_subset_left : A ∩ r '' A ⊆ A)).comp h.toFun)
    rw [h3 (h1.trans (map_zero _).symm), map_zero]
  obtain ⟨f1A, f1B, f2A, f2B, key⟩ := sq.charpoly_mul_eq k tP tA tB (TopCat.ofHom t) rfl rfl
    rfl rfl h2 h0
  -- the homeomorphism `r` identifies the two halves
  let eAB : TopCat.of ↥A ≅ TopCat.of ↥(r '' A) := TopCat.isoOfHomeo (r.image A)
  have heAB : eAB.hom ≫ tB = tA ≫ eAB.hom :=
    TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (hrt x).symm)
  have hiAB : ∀ n, IsIso ((fieldHomology k n).map eAB.hom) := fun n => inferInstance
  rw [charpoly_fieldHomology_map_eq_of_isIso k 2 eAB.hom tA tB heAB,
    charpoly_fieldHomology_map_eq_of_isIso k 1 eAB.hom tA tB heAB,
    charpoly_fieldHomology_map_eq_of_isIso k 1 hP (TopCat.ofHom s) tP hhP] at key
  refine ⟨((fieldHomology k 1).map tA).hom.charpoly, ((fieldHomology k 2).map tA).hom.charpoly,
    (LinearMap.charpoly_monic _).ne_zero, (LinearMap.charpoly_monic _).ne_zero, ?_⟩
  rw [← key]
  ring

end FoxMilnor
