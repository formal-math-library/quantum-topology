import Canon.Lemmas.FloerLinks.Webster.CapQuotient
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules
import Canon.Lemmas.GradedModule.Restriction

/-!
# The value of a cap after a straight strand is added

A straight strand added on the right takes the box at a place to the box at a place with one
strand more. Restriction along it carries the quotient by what the box kills to the quotient by
what the new box kills. So, when it carries projectives to projectives, the graded dimensions at
the new triple are the combination of those at the old one with the strand added.

## Main definitions

* `FloerLinks.Webster.restrictMod`: restriction of finite-dimensional modules.
* `FloerLinks.Webster.IsStrandFrame`: a map that takes one box to another.

## Main results

* `FloerLinks.Webster.quotDim_restrictMod`
* `FloerLinks.Webster.pieceSeries_capBimodule_of_frame`
-/

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}

section Restrict

variable {n m : ℕ} {ls : Fin n → I → ℕ} {ls' : Fin m → I → ℕ} {μ μ' : Multiset I}
  (φ : TensorProductAlgebra Q ls μ →ₙₐ[k] TensorProductAlgebra Q ls' μ')
  (hφ : ∀ i, ∀ a ∈ grading C Q D ls μ i, φ a ∈ grading C Q D ls' μ' i)

/-- The restriction of a finite-dimensional module along a map of blocks. -/
noncomputable def restrictMod (M : Mod C Q D ls' μ') : Mod C Q D ls μ :=
  ⟨GradedModuleCatB.restrictObj
      (φ : TensorProductAlgebra Q ls μ →ₙ+* TensorProductAlgebra Q ls' μ')
      hφ M.obj, by
    have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' μ') M.obj) := M.property
    have : Module.Finite k ((toVector C Q D ls').obj M) :=
      Module.Finite.of_surjective
        ({ toFun := fun y : RestrictScalars k (TensorProductAlgebra Q ls' μ') M.obj =>
            ((show M.obj.carrier from y) : (toVector C Q D ls').obj M)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          RestrictScalars k (TensorProductAlgebra Q ls' μ') M.obj →ₗ[k]
            (toVector C Q D ls').obj M)
        fun y => ⟨y, rfl⟩
    let V : Submodule k ((toVector C Q D ls').obj M) :=
      { carrier := {y | φ 1 • ofVector y = ofVector y}
        zero_mem' := smul_zero (A := M.obj.carrier) _
        add_mem' := fun {y y'} hy hy' => by
          show φ 1 • (ofVector y + ofVector y') = ofVector y + ofVector y'
          rw [smul_add, hy, hy']
        smul_mem' := fun r y hy => by
          show φ 1 • (algebraMap k (TensorProductAlgebra Q ls' μ') r • ofVector y) =
            algebraMap k (TensorProductAlgebra Q ls' μ') r • ofVector y
          rw [GradedModuleCatB.smul_algebraMap_smul, hy] }
    refine Module.Finite.of_surjective
      ({ toFun := fun y => (RestrictScalars.addEquiv k (TensorProductAlgebra Q ls μ) _).symm
            ⟨ofVector y.1, y.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun r y => ?_ } : V →ₗ[k] RestrictScalars k (TensorProductAlgebra Q ls μ)
          (GradedModuleCatB.restrictObj
            (φ : TensorProductAlgebra Q ls μ →ₙ+* TensorProductAlgebra Q ls' μ') hφ M.obj))
      fun x => ⟨⟨x.1, x.2⟩, rfl⟩
    refine Subtype.ext ?_
    show algebraMap k (TensorProductAlgebra Q ls' μ') r • ofVector y.1 =
      φ (algebraMap k (TensorProductAlgebra Q ls μ) r) • ofVector y.1
    rw [Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one r, map_smul,
      ← mul_one (φ 1), ← smul_mul_assoc, mul_one, ← smul_one_mul r (φ 1),
      mul_smul_obj M.obj, y.2]⟩

end Restrict

section Frame

variable [Fintype I] [DecidableEq I] {w : List I}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}
  {l' : ℕ} {lamPlus' : Fin (l' + 2) → I → ℕ} {j' : Fin (l' + 1)} {ν' : Multiset I}
  (x : CapPlace lamPlus j ν) (x' : CapPlace lamPlus' j' ν')

/-- A map of blocks takes the box at `x` to the box at `x'`: the idempotent of the box to that of
the new box, and what the box kills to what the new box kills. -/
structure IsStrandFrame (C : CartanDatum I) [Fact (IsParameterPolynomials C Q)] (D : ℕ)
    (w : List I)
    (φ : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₙₐ[k]
      TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j')) : Prop where
  shift_eq : boxShift C w (lamPlus j.castSucc) = boxShift C w (lamPlus' j'.castSucc)
  map_capIdem : φ (capIdem C Q w x) = capIdem C Q w x'
  map_mem : ∀ g ∈ boxKilled C Q D w x, φ g ∈ boxKilled C Q D w x'
  mem_image : ∀ g ∈ boxKilled C Q D w x',
    φ 1 * g ∈ Submodule.span (TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j'))ᵐᵒᵖ
      (φ '' (boxKilled C Q D w x : Set _))

variable {x x'}
  {φ : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₙₐ[k]
    TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j')}
  (hφ : ∀ i, ∀ a ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) i,
    φ a ∈ grading C Q D lamPlus' (ν' + capContent C w lamPlus' j') i)
  (hF : IsStrandFrame x x' C D w φ)

include hF

omit [Fintype I] [DecidableEq I] in
/-- **Restriction carries one quotient to the other.** -/
theorem quotDim_restrictMod (N : Mod C Q D lamPlus' (ν' + capContent C w lamPlus' j')) (i : ℤ) :
    quotDim x (restrictMod φ hφ N) i = quotDim x' N i := by
  let N₀ := restrictMod φ hφ N
  let Z := (toVector C Q D lamPlus).obj N₀
  let Z' := (toVector C Q D lamPlus').obj N
  have halg : ∀ r, φ (algebraMap k _ r) = algebraMap k _ r * φ 1 := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, smul_one_mul]
  let incl : Z →ₗ[k] Z' :=
    { toFun := fun y => (ofVector y).1
      map_add' := fun _ _ => rfl
      map_smul' := fun r y => (congrArg (fun a => a • (ofVector y).1) (halg r)).trans
        ((mul_smul_obj N.obj _ _ _).trans (congrArg _ (ofVector y).2)) }
  let cut : Z' →ₗ[k] Z :=
    { toFun := fun y => (⟨φ 1 • ofVector y, by
          show φ 1 • φ 1 • ofVector y = φ 1 • ofVector y
          rw [← mul_smul_obj, ← map_mul, one_mul]⟩ : N₀.obj.carrier)
      map_add' := fun y y' => Subtype.ext (smul_add _ _ _)
      map_smul' := fun r y => Subtype.ext <| by
        show φ 1 •
            (algebraMap k (TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j'))
            r • ofVector y) =
          φ (algebraMap k (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) r) •
            (φ 1 • ofVector y)
        rw [halg, ← mul_smul_obj, ← mul_smul_obj, mul_assoc, ← map_mul, one_mul,
          Algebra.commutes] }
  have hincl : killedPart x N₀ ≤ (killedPart x' N).comap incl := Submodule.span_le.2
    fun y ⟨g, hg, n, hy⟩ => Submodule.subset_span ⟨φ g, hF.map_mem g hg, n.1,
      congrArg Subtype.val hy⟩
  have hcut : killedPart x' N ≤ (killedPart x N₀).comap cut := Submodule.span_le.2 <| by
    rintro y ⟨g, hg, n, hy⟩
    have key : ∀ h ∈ Submodule.span
        (TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j'))ᵐᵒᵖ
        (φ '' (boxKilled C Q D w x : Set _)),
        ∀ n : N.obj.carrier, cut (h • n) ∈ killedPart x N₀ := by
      intro h hh
      induction hh using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨g₀, hg₀, rfl⟩ := hy
        intro n
        refine Submodule.subset_span ⟨g₀, hg₀, ⟨φ 1 • n, ?_⟩, Subtype.ext ?_⟩
        · show φ 1 • φ 1 • n = φ 1 • n
          rw [← mul_smul_obj, ← map_mul, one_mul]
        · show φ 1 • φ g₀ • n = φ g₀ • φ 1 • n
          rw [← mul_smul_obj, ← mul_smul_obj, ← map_mul, ← map_mul, one_mul, mul_one]
      | zero =>
        intro n
        rw [zero_smul]
        exact (map_zero cut).symm ▸ zero_mem _
      | add h h' _ _ hh hh' =>
        intro n
        rw [add_smul]
        exact (map_add cut _ _).symm ▸ add_mem (hh n) (hh' n)
      | smul a h _ hh =>
        intro n
        rw [show (a • h) • n = h • a.unop • n from mul_smul_obj N.obj _ _ _]
        exact hh _
    have hy' : cut y = cut ((φ 1 * g) • n) := Subtype.ext <| by
      show φ 1 • ofVector y = φ 1 • (φ 1 * g) • n
      rw [hy, ← mul_smul_obj, ← mul_smul_obj, ← mul_assoc, ← map_mul, one_mul]
    show cut y ∈ killedPart x N₀
    rw [hy']
    exact key _ (hF.mem_image g hg) n
  let f := (killedPart x N₀).mapQ (killedPart x' N) incl hincl
  let g := (killedPart x' N).mapQ (killedPart x N₀) cut hcut
  have hkill : ∀ y : Z', y - incl (cut y) ∈ killedPart x' N := fun y =>
    Submodule.subset_span ⟨1 - capIdem C Q w x', Submodule.subset_span (Set.mem_insert _ _),
      (1 - φ 1) • ofVector y, by
        show ofVector y - φ 1 • ofVector y = _
        rw [← mul_smul_obj, sub_mul, one_mul, mul_sub, mul_one, ← hF.map_capIdem, ← map_mul,
          mul_one, sub_self, sub_zero, sub_smul, one_smul]⟩
  let e : (Z ⧸ killedPart x N₀) ≃ₗ[k] Z' ⧸ killedPart x' N :=
    LinearEquiv.ofLinearMap f g
      (Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        ((Submodule.Quotient.eq _).2 (hkill y)).symm))
      (Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg (killedPart x N₀).mkQ (Subtype.ext (ofVector y).2)))
  show Module.finrank k ((degreePart i N₀).map (killedPart x N₀).mkQ) =
    Module.finrank k ((degreePart i N).map (killedPart x' N).mkQ)
  rw [← e.finrank_map_eq ((degreePart i N₀).map (killedPart x N₀).mkQ)]
  suffices h : ((degreePart i N₀).map (killedPart x N₀).mkQ).map (e : _ →ₗ[k] _) =
      (degreePart i N).map (killedPart x' N).mkQ by rw [h]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨incl y, hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, ⟨cut y, ?_, rfl⟩, ((Submodule.Quotient.eq _).2 (hkill y)).symm⟩
    show φ 1 • ofVector y ∈ N.obj.deg i
    have h := N.obj.smul_mem (hφ 0 1 SetLike.GradedOne.one_mem) hy
    rwa [zero_add] at h

variable (hcap : HasCapModules C Q D w lamPlus j ν) (hcap' : HasCapModules C Q D w lamPlus' j' ν')

include hcap hcap'

omit [Fintype I] in
/-- **The value after the strand is added**: the values at the old triple, as a combination of
graded dimensions, give those at the new triple with the strand added. -/
theorem pieceSeries_capBimodule_of_frame [NeZero D]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (capBimodule C Q D w lamPlus j ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j'))
      (capBimodule C Q D w lamPlus' j' ν').carrier)]
    (hspan : HasProjectiveSpan (Q := Q) C D lamPlus (ν + capContent C w lamPlus j))
    (hshift : CommutesWithShifts (tensorWith (capBimodule C Q D w lamPlus j ν)))
    (s : StendhalTriple lamPlus' (ν' + capContent C w lamPlus' j'))
    (hproj : Projective (restrictMod φ hφ (projObj C Q D s)))
    (ι : StendhalTriple lamPlus (ν + capContent C w lamPlus j) →
      StendhalTriple lamPlus' (ν' + capContent C w lamPlus' j'))
    (hι : ∀ u, φ (TensorProductAlgebra.idem Q lamPlus u) =
      TensorProductAlgebra.idem Q lamPlus' (ι u))
    (b : StendhalTriple lamPlus (ν + capContent C w lamPlus j) → QSeries)
    (hb : ∀ t, pieceSeries x.triple
        ((tensorWith (capBimodule C Q D w lamPlus j ν)).obj (projObj C Q D t)) =
      ∑ u, b u * gram C Q D lamPlus u t) :
    pieceSeries x'.triple
        ((tensorWith (capBimodule C Q D w lamPlus' j' ν')).obj (projObj C Q D s)) =
      ∑ u, b u * gram C Q D lamPlus' (ι u) s := by
  classical
  let N₀ := restrictMod φ hφ (projObj C Q D s)
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  have hpiece : ∀ u, pieceSeries u N₀ = gram C Q D lamPlus' (ι u) s := fun u => by
    rw [← pieceSeries_projObj]
    refine qSeries_ext fun i => congrArg Nat.cast (LinearEquiv.finrank_eq
      { toFun := fun y => ⟨(ofVector y.1).1, y.2.1, by
          rw [← hι]
          exact congrArg Subtype.val y.2.2⟩
        invFun := fun y => ⟨(⟨ofVector y.1, by
            show φ 1 • ofVector y.1 = ofVector y.1
            rw [← y.2.2, ← mul_smul_obj, ← hι, ← map_mul, one_mul]⟩ : N₀.obj.carrier),
          y.2.1,
          Subtype.ext (by
            show φ (TensorProductAlgebra.idem Q lamPlus u) • ofVector y.1 = ofVector y.1
            rw [hι]
            exact y.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r y => Subtype.ext (by
          show φ
              (algebraMap k (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) r) •
              (ofVector y.1).1 =
            algebraMap k (TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j')) r •
              (ofVector y.1).1
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
            ← smul_one_mul r (φ 1), mul_smul_obj]
          exact congrArg _ (ofVector y.1).2) })
  have hvalue : pieceSeries x'.triple
      ((tensorWith (capBimodule C Q D w lamPlus' j' ν')).obj (projObj C Q D s)) =
      pieceSeries x.triple ((tensorWith (capBimodule C Q D w lamPlus j ν)).obj N₀) := by
    refine qSeries_ext fun i => congrArg Nat.cast ?_
    rw [finrank_piece_tensorWith_capBimodule hcap', finrank_piece_tensorWith_capBimodule hcap,
      quotDim_restrictMod hφ hF, hF.shift_eq]
  obtain ⟨d, hd, c, hc, hc'⟩ := exists_mul_pieceSeries_eq_sum hspan
    (tensorWith (capBimodule C Q D w lamPlus j ν)) hshift x.triple N₀ hproj
  refine mul_left_cancel₀ hd ?_
  rw [hvalue, hc', Finset.mul_sum]
  simp only [hb, Finset.mul_sum, ← hpiece, mul_left_comm d, hc, pieceSeries_projObj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

end Frame

end FloerLinks.Webster
