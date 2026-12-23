import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.FurtherTheory.PointDefects.FillValue
import Canon.Lemmas.FurtherTheory.PointDefects.StratumBalls
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique

/-!
# Point insertions in a region of the trivial Reshetikhin–Turaev theory

A sphere inside a region has a one-dimensional space of states, which the ball spans.  So the
algebra of point insertions in a region is the field.

## Main results

* `FurtherTheory.EulerRT.bijective_smul_stateOf`: the states on a sphere inside a region.
* `FurtherTheory.EulerRT.isPointAlgebra_region`: the algebra of point insertions in a region.
-/

universe u

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

section Regions

variable {c : ℕ} {K : StratifiedComplex (eulerRTData k).Label c}

theorem isEmpty_surfaceCell_of_regions (h : ∀ s x, K.label s = some x → x.1 = 3) :
    IsEmpty (SurfaceCell K) :=
  ⟨fun t => absurd (Fin.val_eq_of_eq (h _ _ t.label_eq)) (by simp)⟩

theorem isEmpty_lineCell_of_regions (h : ∀ s x, K.label s = some x → x.1 = 3) :
    IsEmpty (LineCell K) :=
  ⟨fun t => absurd (Fin.val_eq_of_eq (h _ _ t.label_eq)) (by simp)⟩

/-- A bordism that consists of regions acts by a scalar other than zero. -/
theorem exists_value_apply_of_regions {M N : DefectObj (eulerRTData k)} {W : DefectBordism M N}
    (hW : ∀ s x, W.complex.label s = some x → x.1 = 3) {μ ν}
    (d : Framing W.complex W.inMap W.outMap μ ν) :
    ∃ r : k, r ≠ 0 ∧ ∀ (f : EndColouring M.complex → k) a b, value d f b = r * f a := by
  have hM : ∀ s x, M.complex.label s = some x → x.1 = 3 := fun s x hx =>
    hW _ x ((W.label_in s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have hN : ∀ s x, N.complex.label s = some x → x.1 = 3 := fun s x hx =>
    hW _ x ((W.label_out s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have h₂ := isEmpty_surfaceCell_of_regions hW
  have := isEmpty_lineCell_of_regions hW
  have := isEmpty_surfaceCell_of_regions hM
  have := isEmpty_lineCell_of_regions hM
  have := isEmpty_surfaceCell_of_regions hN
  have := isEmpty_lineCell_of_regions hN
  have := finite_endColouring M.complex
  let _ := Fintype.ofFinite (EndColouring M.complex)
  refine ⟨regionFactor W.complex (ends M.complex N.complex W.inMap W.outMap),
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun _ => Units.ne_zero _,
    fun f a b => ?_⟩
  let c : Colouring W.complex W.inMap W.outMap a b :=
    ⟨(fun q => isEmptyElim q.1, isEmptyElim), isEmptyElim, fun e => isEmptyElim e,
      fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  refine (Finset.sum_eq_single a (fun a' _ h => absurd (Subsingleton.elim a' a) h)
    fun h => absurd (Finset.mem_univ a) h).trans (congrArg (· * f a)
      ((congrArg (regionFactor _ _ * ·) ?_).trans (mul_one _)))
  refine (finsum_eq_single _ c fun c' h => absurd (Subsingleton.elim c' c) h).trans ?_
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (finprod_of_isEmpty _) ?_) ?_)
    (finprod_of_isEmpty _)).trans (by rw [mul_one, mul_one, mul_one])
  · exact finprod_eq_one_of_forall_eq_one fun q => (h₂.false q.1.1.1).elim
  · exact finprod_eq_one_of_forall_eq_one fun q => (h₂.false q.1.2.1).elim

end Regions

variable {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z.obj X →ₗ[k] (EndColouring X.complex → k)}

/-- The state of a bordism that consists of regions spans the space of its end, which has dimension
one. -/
theorem bijective_smul_stateOf (hZ : IsEulerRTTheory Z ι) {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty _) S}
    (hB : ∀ s x, B.complex.label s = some x → x.1 = 3) :
    Function.Bijective (LinearMap.toSpanSingleton k (Z.obj S) (stateOf Z B)) := by
  have hS : ∀ s x, S.complex.label s = some x → x.1 = 3 := fun s x hx =>
    hB _ x ((B.label_out s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have := isEmpty_surfaceCell_of_regions hS
  have := isEmpty_lineCell_of_regions hS
  have : IsEmpty (SurfaceCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty (LineCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  obtain ⟨μ⟩ := nonempty_endFraming (DefectObj.empty (eulerRTData k))
  obtain ⟨ν⟩ := nonempty_endFraming S
  obtain ⟨d⟩ := nonempty_eulerFraming B μ ν
  let a : EndColouring (DefectObj.empty (eulerRTData k)).complex := (isEmptyElim, isEmptyElim)
  let b : EndColouring S.complex := (isEmptyElim, isEmptyElim)
  obtain ⟨r, hr, h⟩ := exists_value_apply_of_regions hB d
  have h' (c : k) : ι S ν (c • stateOf Z B) b = c * r := by
    refine (congrFun (map_smul (ι S ν) c _) b).trans (congrArg (c * ·) ?_)
    refine (congrFun (hZ.2.2.1 _ _ μ ν B d _) b).trans ((h _ a b).trans ?_)
    exact (congrArg (r * ·) (unit_apply hZ μ a)).trans (mul_one r)
  refine ⟨fun c c' hc => mul_right_cancel₀ hr ?_, fun ψ => ⟨ι S ν ψ b / r, hZ.1 S ν ?_⟩⟩
  · exact (h' c).symm.trans ((congrArg (fun ψ => ι S ν ψ b) hc).trans (h' c'))
  · exact funext fun b' => Subsingleton.elim b b' ▸ (h' _).trans (div_mul_cancel₀ _ hr)

/-- The ball around a point of a region consists of this region. -/
theorem eq_of_isStratumBall_region {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty _) S} {φ : (eulerRTData k).Label 3}
    (hB : IsStratumBall B ⟨3, φ⟩) (s : Finset ℕ) (x) (hx : B.complex.label s = some x) :
    x = ⟨3, φ⟩ := by
  obtain ⟨a, -, ha, hl, -⟩ := hB
  by_cases hs : s = {a}
  · exact Option.some_inj.1 (hx.symm.trans (hs ▸ hl))
  · have hx' := (ha.label_insert s (mem_faces.2 (Option.isSome_of_eq_some hx)) hs).trans hx
    exact ((B.frontier hx' (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a s))
      hl).resolve_right fun h => absurd (Fin.lt_def.1 h) (by
        simpa using Nat.le_of_lt_succ x.1.2)).symm

/-- **Point insertions in a region**: their algebra is the field, the state of the ball being the
unit. -/
theorem isPointAlgebra_region (hZ : IsEulerRTTheory Z ι) {S : PointSphere (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty _) S.1} {φ : (eulerRTData k).Label 3}
    (hB : IsStratumBall B ⟨3, φ⟩) :
    IsPointAlgebra Z B (LinearMap.toSpanSingleton k (Z.obj S.1) (stateOf Z B)) := by
  have h := bijective_smul_stateOf hZ fun s x hx =>
    congrArg Sigma.fst (eq_of_isStratumBall_region hB s x hx)
  have key {M : DefectObj (eulerRTData k)} (V : S.1 ⟶ M) {T : DefectBordism (DefectObj.empty _) M}
      (hV : B.toHom ≫ V = T.toHom) : (Z.map V).hom (stateOf Z B) = stateOf Z T := by
    rw [stateOf, stateOf, ← hV, Z.map_comp]
    rfl
  refine ⟨h.1, (LinearMap.range_eq_top.2 h.2).trans (eq_top_iff.2 fun ψ _ => ?_).symm,
    one_smul k _, fun W hW a b => ?_⟩
  · obtain ⟨c, rfl⟩ := h.2 ψ
    refine ComplementaryLemmas.PointDefects.mem_invariantStates_iff.2 fun e => ?_
    exact (map_smul _ c _).trans (congrArg (c • ·)
      (key _ (toHom_comp_isoHom_of_isStratumBall (by decide : 1 ≤ 3) hB hB e)))
  · change (a * b) • stateOf Z B = (Functor.LaxMonoidal.μ Z S.1 S.1 ≫ Z.map W).hom
      ((a • stateOf Z B) ⊗ₜ (b • stateOf Z B))
    rw [TensorProduct.smul_tmul_smul, map_smul]
    exact congrArg ((a * b) • ·)
      ((key _ hW).symm.trans (map_fill_apply Z B.toHom W (stateOf Z B)))

end FurtherTheory.EulerRT
