/-
The kernel of the angle of a closed manifold of a knot on the exterior.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.KernelOfPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.OpenEmbeddings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.PieceHom
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.TorusLoops
import Canon.Lemmas.FurtherProofs.PropertyP.End.Generation
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.FibersOverCircle

/-!
# From the closed manifold of a knot to the exterior

The group of the closed manifold of a knot is the amalgam of the group of the exterior and of that
of a circle times a punctured torus along the group of the boundary torus.  When the kernel of the
angle is finitely generated on the closed manifold, so it is on the exterior.

## Main results

* `FurtherProofs.InstantonKnot.surjective_and_fg_ker_exterior`
-/

open Set Topology Real unitInterval GaugeAnalysis.KnotClosure FundamentalGroup
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- A point of the shell. -/
def ShellPoint.base : ShellPoint := (Circle.exp (-(π / 4)), 1, ⟨3 / 2, by norm_num, by norm_num⟩)

/-- **The kernel on the exterior.**  When a map of the closed manifold of a knot to the circle is
the meridian coordinate on the torus piece and its class has a finitely generated kernel, the class
is onto the integers on the exterior and has a finitely generated kernel there too. -/
theorem surjective_and_fg_ker_exterior [PathConnectedSpace K.complement] {E : C(Closed T, Circle)}
    (hE : ∀ y : piece, E ((gluing T).inr y) = torusCoord 0 y.1)
    {θ : FundamentalGroup (Closed T) ((gluing T).inl (ShellPoint.base.inExterior T)) →*
      Multiplicative ℤ} (hθ : ∀ γ, Circle.windingNumber _ (map E _ γ) = θ γ) (h : θ.ker.FG) :
    Function.Surjective (θ.comp (map ⟨(gluing T).inl, (gluing T).continuous_inl⟩ _)) ∧
      (θ.comp (map ⟨(gluing T).inl, (gluing T).continuous_inl⟩ _)).ker.FG := by
  let z : ShellPoint := ShellPoint.base
  let i : C(exteriorInterior T, Closed T) := ⟨(gluing T).inl, (gluing T).continuous_inl⟩
  let j : C(piece, Closed T) := ⟨(gluing T).inr, (gluing T).continuous_inr⟩
  let p : C(ShellPoint, exteriorInterior T) :=
    ⟨ShellPoint.inExterior T, ShellPoint.continuous_inExterior T⟩
  let q : C(ShellPoint, piece) := ⟨ShellPoint.inPiece, ShellPoint.continuous_inPiece⟩
  have hpq : ∀ x, i (p x) = j (q x) := ShellPoint.inl_inExterior T
  have hij : range i ∪ range j = univ := eq_univ_of_forall fun y => by
    obtain ⟨x | x, rfl⟩ := (gluing T).surjective_proj y
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  have hA : IsPathConnected (range i) := PropertyP.isPathConnected_range_inl T
  have hB : IsPathConnected (range j) := PropertyP.isPathConnected_range_inr T
  have hW : IsPathConnected (range i ∩ range j) := PropertyP.isPathConnected_inter T
  have hi : IsOpenEmbedding i := (gluing T).isOpenEmbedding_inl
  have hj : IsOpenEmbedding j := (gluing T).isOpenEmbedding_inr
  have hb : j (q z) = i (p z) := (hpq z).symm
  have hmap : map i (p z) = mapOfEq i rfl := MonoidHom.ext fun c => (mapOfEq_rfl_apply i c).symm
  -- the longitude and the meridian
  let l : Path z z :=
    { toFun := fun t => (z.1 * Circle.exp (2 * π * t), z.2.1, z.2.2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let l' : Path z z :=
    { toFun := fun t => (z.1, z.2.1 * Circle.exp (2 * π * t), z.2.2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hιp : ∀ k : Path z z, mapOfEq i rfl (fromPath (qmk (k.map p.continuous))) =
      mapOfEq j hb (fromPath (qmk (k.map q.continuous))) := fun k => by
    rw [mapOfEq_mk rfl (k.map p.continuous) ((k.map p.continuous).map i.continuous) fun t => rfl,
      mapOfEq_mk hb (k.map q.continuous) ((k.map p.continuous).map i.continuous) fun t =>
        (hpq (k t)).symm]
  have hθ' : ∀ k : Path z z, ∀ Γ : C(I, ℝ), (∀ t, Circle.exp (Γ t) = (k t).2.1) → ∀ {n : ℤ},
      Γ 1 = Γ 0 + n * (2 * π) →
        θ (mapOfEq i rfl (fromPath (qmk (k.map p.continuous)))) = Multiplicative.ofAdd n :=
    fun k Γ hΓ n hn => by
      rw [mapOfEq_mk rfl (k.map p.continuous) ((k.map p.continuous).map i.continuous) fun t => rfl,
        ← hθ]
      refine (Circle.ofAdd_round_monodromy_exp _ _).trans
        ((Circle.fundamentalGroupEquiv_apply_eq_iff
          (((k.map p.continuous).map i.continuous).map E.continuous) Γ
            (fun t => (hΓ t).trans ?_) n).2 hn)
      exact ((congrArg E (hpq (k t))).trans ((hE _).trans (torusCoord_zero _ _ _))).symm
  have hl : ∀ t : I, (l.map q.continuous) t =
      ShellPoint.inPiece (Circle.exp (-(π / 4) + 2 * π * t), z.2.1, z.2.2) := fun t => by
    rw [Circle.exp_add]
    rfl
  have hm := hθ' l' ⟨fun t => 2 * π * t, by fun_prop⟩ (fun t => (one_mul _).symm) (n := 1) (by simp)
  show Function.Surjective (θ.comp (map i (p z))) ∧ (θ.comp (map i (p z))).ker.FG
  rw [hmap]
  refine ⟨fun n => ⟨_ ^ n.toAdd, (map_zpow _ _ _).trans ((congrArg (· ^ n.toAdd) hm).trans
    (by simp [← ofAdd_zsmul]))⟩, ?_⟩
  refine fg_ker_comp_of_amalgam (κ := mapOfEq j hb)
    (l := fromPath (qmk (l.map p.continuous))) (m := fromPath (qmk (l'.map p.continuous)))
    (l' := fromPath (qmk (l.map q.continuous))) (m' := fromPath (qmk (l'.map q.continuous)))
    (range_mapOfEq_sup_range_mapOfEq hi hj hij hA hB hW rfl hb) h (hιp l) (hιp l')
    ((commute_mk_prod (l := l) (l' := l') (fun t => rfl) fun t => rfl).map (map p z))
    (hθ' l ⟨fun _ => 0, continuous_const⟩ (fun t => Circle.exp_zero) (n := 0) (by simp))
    hm (fun W _ a b => ?_) fun H _ f g hf hf' => ?_
  · obtain ⟨ρ, h1, h2⟩ := exists_hom_piece a b z.2.1 z.2.2
    exact ⟨ρ, h1 _ hl, h2 _ fun t => ⟨_, rfl⟩⟩
  · obtain ⟨s, hs, hs'⟩ := ShellPoint.exists_section T
    have : SimplyConnectedSpace (Ioo (1 : ℝ) 2) :=
      have : ContractibleSpace (Ioo (1 : ℝ) 2) :=
        (convex_Ioo (1 : ℝ) 2).contractibleSpace ⟨3 / 2, by norm_num⟩
      inferInstance
    refine exists_monoidHom_of_isOpenEmbedding hi hj hij hA hB hW hpq s hs rfl rfl rfl hb
      (hs' _ z rfl) f g (hom_ext_circle_prod (l := l) (l' := l') (fun t => rfl) (fun t => rfl)
        ?_ ?_)
    · exact (congrArg f (mapOfEq_mk rfl l _ fun t => rfl)).trans
        (hf.trans (congrArg g (mapOfEq_mk rfl l _ fun t => rfl)).symm)
    · exact (congrArg f (mapOfEq_mk rfl l' _ fun t => rfl)).trans
        (hf'.trans (congrArg g (mapOfEq_mk rfl l' _ fun t => rfl)).symm)

end FurtherProofs.InstantonKnot

end
