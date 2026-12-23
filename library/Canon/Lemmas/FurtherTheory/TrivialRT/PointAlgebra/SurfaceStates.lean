import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells
import Canon.Lemmas.FurtherTheory.PointDefects.FillValue
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Product
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Space
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.SurfaceSphere

/-!
# States on the sphere around a point of a surface

The central elements of the algebra of a surface make all states on the sphere around a point of the
surface of the state of the ball, each in one way.

## Main results

* `FurtherTheory.EulerRT.bijective_pointInsertion`: this.
* `FurtherTheory.EulerRT.invariantStates_eq_top`: so all these states are invariant.
-/

open CategoryTheory MonoidalCategory Finset
open DefectTQFT DefectTQFT.Ribbonisation DefectTQFT.StratifiedComplex
open FurtherTheory.EulerExamples FurtherTheory.PointDefects

open scoped TensorProduct

universe u

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k] {σ : SurfaceLabel k}
  {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z.obj X →ₗ[k] (EndColouring X.complex → k)} (hZ : IsEulerRTTheory Z ι)

include hZ

/-- Central elements make the states on the sphere with one circle of one state. -/
theorem exists_bijective_equator : ∃ g : Z.obj (equatorObj σ),
    Function.Bijective (pointInsertion hZ (Equator.side σ 1) g) := by
  obtain ⟨μ⟩ := nonempty_endFraming (equatorObj σ)
  have hr := Equator.range_eq_range_centralState hZ μ
  obtain ⟨g, hg⟩ := hr.ge ⟨1, rfl⟩
  have key (c : Subalgebra.center k σ.carrier) :
      ι _ μ (pointInsertion hZ (Equator.side σ 1) g c) =
        centralState σ.toSurfaceAlgebra Equator.exitVec c := by
    refine (apply_pointInsertion hZ (Equator.side σ 1) g c μ).trans ?_
    rw [hg]
    exact (Equator.mulEdge_centralState c 1).trans (by rw [mul_one])
  refine ⟨g, fun c c' h => ?_, fun ψ => ?_⟩
  · exact centralState_injective σ.toSurfaceAlgebra Equator.span_exitVec
      ((key c).symm.trans ((congrArg (ι _ μ) h).trans (key c')))
  · obtain ⟨c, hc⟩ := hr.le ⟨ψ, rfl⟩
    exact ⟨c, hZ.1 _ μ ((key c).trans hc)⟩

omit hZ in
/-- A triangle at an edge of a surface is in this surface. -/
theorem label_of_subset {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
    {t : SurfaceCell W.complex} {s : Finset ℕ} (hs : s ⊆ t.cell)
    (h : W.complex.label s = some ⟨2, σ⟩) : t.label = σ := by
  rcases W.frontier t.label_eq hs h with h | h
  · exact (eq_of_heq (Sigma.mk.inj h).2).symm
  · exact absurd h (lt_irrefl _)

/-- Central elements make the states on a sphere with one circle of one state. -/
theorem exists_bijective_pointInsertion {S : DefectObj (eulerRTData k)}
    (e : Iso S.complex (equatorObj σ).complex) {s : SurfaceCell S.complex} (hs : s.label = σ) :
    ∃ g : Z.obj S, Function.Bijective (pointInsertion hZ s g) := by
  subst hs
  obtain ⟨g, hg⟩ := exists_bijective_equator hZ (σ := s.label)
  obtain ⟨W, hW, hW'⟩ := exists_isShell e
  obtain ⟨t, ht⟩ := exists_triangle_in W s
  obtain ⟨t', ht'⟩ := exists_triangle_out W (Equator.side s.label 1)
  have h := surfaceJoined_of_isShell hW isPreconnected_equator
    (label_of_subset ht ((W.label_in _ (cell_mem_faces s)).trans s.label_eq))
    (label_of_subset ht' ((W.label_out _ (cell_mem_faces _)).trans (SurfaceCell.label_eq _)))
  have hm : Function.Bijective (Z.map W.toHom).hom :=
    hW'.symm ▸ (Z.mapIso (isoOfIso e)).toLinearEquiv.bijective
  obtain ⟨g, rfl⟩ := hm.2 g
  have key : (Z.map W.toHom).hom ∘ pointInsertion hZ s g =
      pointInsertion hZ (Equator.side s.label 1) ((Z.map W.toHom).hom g) :=
    funext fun c => map_centralOp hZ ht ht' h _ g
  exact ⟨g, (hm.of_comp_iff' _).1 (key ▸ hg)⟩

/-- Central elements make the states on the boundary of a ball on a surface of that of the ball. -/
theorem bijective_pointInsertion {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty (eulerRTData k)) S} (hB : IsStratumBall B ⟨2, σ⟩)
    {W : DefectBordism (S.tensor S) S}
    (hW : ∀ t t' : SurfaceCell W.complex, SurfaceJoined W.complex ∅ t t')
    (hBW : fill B.toHom W.toHom = 𝟙 S) {s : SurfaceCell S.complex} (hs : s.label = σ) :
    Function.Bijective (pointInsertion hZ s (stateOf Z B)) := by
  obtain ⟨e⟩ := nonempty_iso_equator hB
  obtain ⟨g, hg⟩ := exists_bijective_pointInsertion hZ e hs
  obtain ⟨c, hc⟩ := hg.2 (stateOf Z B)
  have h : g = (Z.map W.toHom).hom
      ((Functor.LaxMonoidal.μ Z S S).hom (g ⊗ₜ stateOf Z B)) := by
    refine Eq.trans ?_ (map_fill_apply Z B.toHom W.toHom g)
    rw [hBW, Z.map_id]
    rfl
  obtain ⟨d, hd⟩ := hg.2 ((Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (g ⊗ₜ g)))
  have hcd : c * d = 1 := hg.1 (by
    rw [pointInsertion_one, ← pointInsertion_pointInsertion, hd]
    refine (map_tmul_centralOp _ hZ hW s g g).symm.trans (Eq.trans ?_ h.symm)
    exact congrArg (fun v => (Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (g ⊗ₜ v))) hc)
  have key : ⇑(pointInsertion hZ s (stateOf Z B)) = pointInsertion hZ s g ∘ (· * c) :=
    funext fun a => (congrArg (pointInsertion hZ s · a) hc.symm).trans
      (pointInsertion_pointInsertion hZ s g a c)
  rw [key]
  exact hg.comp ⟨fun a b h => by simpa [mul_assoc, hcd] using congrArg (· * d) h,
    fun a => ⟨a * d, by simp [mul_assoc, mul_comm d, hcd]⟩⟩

/-- All states on the boundary of a ball on a surface are invariant. -/
theorem invariantStates_eq_top {S : PointSphere (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty (eulerRTData k)) S.1} (hB : IsStratumBall B ⟨2, σ⟩)
    {s : SurfaceCell S.1.complex} (hs : s.label = σ)
    (h : Function.Surjective (pointInsertion hZ s (stateOf Z B))) :
    invariantStates Z S = ⊤ := by
  refine eq_top_iff.2 fun ψ _ => ComplementaryLemmas.PointDefects.mem_invariantStates_iff.2 fun e => ?_
  obtain ⟨c, rfl⟩ := h ψ
  obtain ⟨W, hW, hW'⟩ := exists_isShell e
  obtain ⟨t, ht⟩ := exists_triangle_in W s
  obtain ⟨t', ht'⟩ := exists_triangle_out W s
  have hj := surfaceJoined_of_isShell hW (isPreconnected_of_isStratumBall hB)
    (label_of_subset ht ((W.label_in _ (cell_mem_faces s)).trans (hs ▸ s.label_eq)))
    (label_of_subset ht' ((W.label_out _ (cell_mem_faces s)).trans (hs ▸ s.label_eq)))
  rw [← hW']
  refine (map_centralOp hZ ht ht' hj _ _).trans (congrArg (pointInsertion hZ s · c) ?_)
  exact congrArg (fun f => (Functor.LaxMonoidal.ε Z ≫ f).hom (1 : k)) ((Z.map_comp _ _).symm.trans
    (congrArg Z.map (hW' ▸ toHom_comp_isoHom_of_isStratumBall one_le_two hB hB e)))

end FurtherTheory.EulerRT
