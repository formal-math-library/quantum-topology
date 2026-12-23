/-
The signed sum of an alternating sum of faces over an oriented triangulation.
-/
import Canon.Triangulation.Simplex
import Canon.Lemmas.Triangulation.CylinderCocycles
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Convex.Contractible

/-!
# Coboundaries on an oriented triangulation

## Main results

* `FurtherTheory.CraneYetter.sum_sign_alternating_faces`: a coboundary adds up to zero over a
  cycle.
* `FurtherTheory.CraneYetter.mem_range_coboundary_of_bottom`: a 2-cocycle of a cylinder that is
  exact at the bottom end is exact.
-/

open AlgebraicTopology Module

namespace FurtherTheory.CraneYetter

/-- The alternating sums of the values on the faces add up to zero over the signed top simplices
of an oriented triangulation. -/
theorem sum_sign_alternating_faces {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {d : ℕ} (o : T.Orientation (d + 1)) {A : Type*} [AddCommGroup A] (κ : T.Simplex d → A) :
    ∑ s : T.Simplex (d + 1), ((o.sign s : ℤˣ) : ℤ) •
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • κ (s.face i) = 0 := by
  classical
  have h : ∀ (s : T.Simplex (d + 1)) (i : Fin (d + 2)), κ (s.face i) =
      ∑ t : T.Simplex d, (if s.1.erase (s.vertex i) = t.1 then (1 : ℤ) else 0) • κ t := by
    intro s i
    rw [Finset.sum_eq_single (s.face i) (fun t _ ht => by
      rw [if_neg fun h => ht (Subtype.ext h.symm), zero_smul]) (by simp)]
    exact ((congrArg (· • κ (s.face i)) (if_pos rfl)).trans (one_smul ℤ _)).symm
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [← Finset.sum_smul]
  have ht := o.boundary_eq_zero t.1 t.2.1
  rw [finsum_eq_sum_of_fintype] at ht
  have hterm : ∀ (s : T.Simplex (d + 1)) (i : Fin (d + 2)),
      ((o.sign s : ℤˣ) : ℤ) * ((-1 : ℤ) ^ (i : ℕ) *
        if s.1.erase (s.vertex i) = t.1 then (1 : ℤ) else 0) =
        if s.1.erase (s.vertex i) = t.1 then (-1 : ℤ) ^ (i : ℕ) * (o.sign s : ℤ) else 0 :=
    fun s i => by split_ifs <;> ring
  simp only [hterm]
  rw [ht, zero_smul]

variable {F : Type} [Field F] {X : Type} [TopologicalSpace X] {T : TriangulationB X}
  (Z : T.Cylinder)

/-- The restriction to the bottom end commutes with the coboundary. -/
theorem bottomCochain_coboundary (m : Z.toTriangulationB.Simplex 1 → F) :
    Z.bottomCochain 2 (TriangulationB.simplicialCoboundaryOne F Z.toTriangulationB m) =
      TriangulationB.simplicialCoboundaryOne F T (Z.bottomCochain 1 m) := by
  funext q
  simp only [TriangulationB.Cylinder.bottomCochain, LinearMap.funLeft_apply,
    TriangulationB.simplicialCoboundaryOne_apply, TriangulationB.Simplex.map_face]

/-- **The bottom end detects the classes of a cylinder.** A 2-cocycle of a triangulated cylinder
whose restriction to the bottom end is a coboundary is a coboundary. -/
theorem mem_range_coboundary_of_bottom {l : Z.toTriangulationB.Simplex 2 → F}
    (hl : TriangulationB.simplicialCoboundaryTwo F Z.toTriangulationB l = 0)
    (hb : Z.bottomCochain 2 l ∈ LinearMap.range (TriangulationB.simplicialCoboundaryOne F T)) :
    l ∈ LinearMap.range (TriangulationB.simplicialCoboundaryOne F Z.toTriangulationB) := by
  set δW := TriangulationB.simplicialCoboundaryOne F Z.toTriangulationB
  set δT := TriangulationB.simplicialCoboundaryOne F T
  let ZW := LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F Z.toTriangulationB)
  let ZT := LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F T)
  let BW : Submodule F ZW := (LinearMap.range δW).comap ZW.subtype
  let BT : Submodule F ZT := (LinearMap.range δT).comap ZT.subtype
  have hres : ∀ x ∈ ZW, Z.bottomCochain 2 x ∈ ZT := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    funext q
    have h := congrFun hx (q.map Z.bottom Z.bottom_mem)
    simpa only [TriangulationB.simplicialCoboundaryTwo_apply, TriangulationB.Cylinder.bottomCochain,
      LinearMap.funLeft_apply, TriangulationB.Simplex.map_face, Pi.zero_apply] using h
  let R : ZW →ₗ[F] ZT := (Z.bottomCochain 2).restrict hres
  have hBR : BW ≤ BT.comap R := fun x hx => by
    obtain ⟨m, hm⟩ := hx
    exact ⟨Z.bottomCochain 1 m, (bottomCochain_coboundary Z m).symm.trans (congrArg _ hm)⟩
  let R' : (ZW ⧸ BW) →ₗ[F] ZT ⧸ BT := BW.mapQ BT R hBR
  have hsurj : Function.Surjective R' := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx, hxy⟩ := Z.exists_cocycle_bottomCochain (LinearMap.mem_ker.1 y.2)
    exact ⟨Submodule.Quotient.mk ⟨x, LinearMap.mem_ker.2 hx⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext hxy)⟩
  have hdim : ∀ {Y : Type} [TopologicalSpace Y] (U : TriangulationB Y),
      finrank F (LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F U) ⧸
        (LinearMap.range (TriangulationB.simplicialCoboundaryOne F U)).comap
          (LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F U)).subtype) =
      finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 2).obj (ModuleCat.of F F)).obj
        (TopCat.of Y)) := by
    intro Y _ U
    have h1 := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (TriangulationB.simplicialCoboundaryOne F U)).comap
        (LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F U)).subtype)
    have hle : LinearMap.range (TriangulationB.simplicialCoboundaryOne F U) ≤
        LinearMap.ker (TriangulationB.simplicialCoboundaryTwo F U) := by
      rintro _ ⟨m, rfl⟩
      exact LinearMap.mem_ker.2 (TriangulationB.simplicialCoboundaryTwo_comp_one F U m)
    have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have h3 := TriangulationB.finrank_simplicialCocycles_two_eq F U
    omega
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let e : ContinuousMap.HomotopyEquiv (X × unitInterval) X :=
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
      (ContractibleSpace.hequiv_unit' (X := unitInterval)).some).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv
  have heq : finrank F (ZW ⧸ BW) = finrank F (ZT ⧸ BT) := by
    rw [hdim Z.toTriangulationB, hdim T]
    exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of F F) 2 e).finrank_eq
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hsurj
  have h0 : R' (Submodule.Quotient.mk ⟨l, LinearMap.mem_ker.2 hl⟩) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hb
  exact (Submodule.Quotient.mk_eq_zero BW).1 (hinj (h0.trans (map_zero R').symm))

end FurtherTheory.CraneYetter
