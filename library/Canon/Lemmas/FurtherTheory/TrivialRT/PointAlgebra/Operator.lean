import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Transport

/-!
# Central elements act on state spaces

The centre of the algebra of a surface acts on the state space of an object at each edge in which
the surface meets the object.  The action is natural: it does not depend on the edge of the surface.

## Main definitions

* `FurtherTheory.EulerRT.centralOp`: this action.
* `FurtherTheory.EulerRT.pointInsertion`: the states that central elements make of one state.

## Main results

* `FurtherTheory.EulerRT.map_centralOp`: naturality.
-/

universe u

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k] {X Y : DefectObj (eulerRTData k)}

/-- The two edges over an edge of a surface in a cylinder are joined. -/
theorem surfaceJoined_cylinder (s : SurfaceCell X.complex) :
    ∃ t t' : SurfaceCell (DefectBordism.cylinder X).complex,
      s.cell.image (DefectBordism.cylinder X).inMap ⊆ t.cell ∧
      s.cell.image (DefectBordism.cylinder X).outMap ⊆ t'.cell ∧
      SurfaceJoined (DefectBordism.cylinder X).complex ∅ t t' := by
  obtain ⟨u, w, huw, hs⟩ : ∃ u w, u < w ∧ s.cell = {u, w} := by
    obtain ⟨u, w, huw, hs⟩ := card_eq_two.1 (Nat.add_right_cancel s.card_eq)
    rcases huw.lt_or_gt with h | h
    · exact ⟨u, w, h, hs⟩
    · exact ⟨w, u, h, hs.trans (pair_comm u w)⟩
  have hl : ∀ T : Finset ℕ, T.image (· / 3) = {u, w} → (∀ p ∈ T, ∀ q ∈ T, p % 3 ≤ q % 3 + 1) →
      (∀ p ∈ T, ∀ q ∈ T, p % 3 < q % 3 → p / 3 ≤ q / 3) →
        (DefectBordism.cylinder X).complex.label T = some ⟨2, s.label⟩ := fun T h h₁ h₂ =>
    (if_pos ⟨h₁, h₂⟩).trans ((congrArg X.complex.label (h.trans hs.symm)).trans s.label_eq)
  have tri : ∀ i < 2, ∃ t t' : SurfaceCell (DefectBordism.cylinder X).complex,
      t.cell = {3 * u + i, 3 * w + i, 3 * w + (i + 1)} ∧
      t'.cell = {3 * u + i, 3 * u + (i + 1), 3 * w + (i + 1)} ∧
      SurfaceJoined (DefectBordism.cylinder X).complex ∅ t t' := fun i hi => by
    have hu : (3 * u + i) / 3 = u ∧ (3 * u + (i + 1)) / 3 = u := by omega
    have hw : (3 * w + i) / 3 = w ∧ (3 * w + (i + 1)) / 3 = w := by omega
    refine ⟨.mk _ s.label (hl {3 * u + i, 3 * w + i, 3 * w + (i + 1)} ?_ ?_ ?_)
        (card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩),
      .mk _ s.label (hl {3 * u + i, 3 * u + (i + 1), 3 * w + (i + 1)} ?_ ?_ ?_)
        (card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩), rfl, rfl,
      .single ⟨{3 * u + i, 3 * w + (i + 1)}, s.label, empty_subset _,
        insert_subset_insert _ (subset_insert _ _), insert_subset_insert _ (subset_insert _ _),
        card_pair (by omega), hl _ ?_ ?_ ?_⟩⟩
    all_goals first
      | simp [image_insert, hu, hw]; done
      | intro p hp q hq; simp only [mem_insert, mem_singleton] at hp hq; omega
  obtain ⟨t₀, t₀', h₀, h₀', hj₀⟩ := tri 0 (by omega)
  obtain ⟨t₁, t₁', h₁, h₁', hj₁⟩ := tri 1 (by omega)
  refine ⟨t₀, t₁', ?_, ?_, hj₀.trans (.head ⟨{3 * u + 1, 3 * w + 1}, s.label, empty_subset _,
    ?_, ?_, card_pair (by omega), hl _ ?_ ?_ ?_⟩ hj₁)⟩
  · rw [hs, h₀, image_insert, image_singleton]
    exact insert_subset_insert _ (singleton_subset_iff.2 (mem_insert_self _ _))
  · rw [hs, h₁', image_insert, image_singleton]
    exact subset_insert _ _
  · rw [h₀']
    exact subset_insert _ _
  · rw [h₁]
    exact insert_subset_insert _ (singleton_subset_iff.2 (mem_insert_self _ _))
  · have hu : (3 * u + 1) / 3 = u := by omega
    have hw : (3 * w + 1) / 3 = w := by omega
    simp [image_insert, hu, hw]
  all_goals
    intro p hp q hq
    simp only [mem_insert, mem_singleton] at hp hq
    omega

variable {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z.obj X →ₗ[k] (EndColouring X.complex → k)} (hZ : IsEulerRTTheory Z ι)
include hZ

/-- A central element that acts at an edge acts on the state space. -/
theorem exists_centralOp (s : SurfaceCell X.complex)
    (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier) :
    ∃ g : Module.End k (Z.obj X), ∀ μ v, ι X μ (g v) = mulEdge s (z s.label) (ι X μ v) := by
  obtain ⟨μ⟩ := nonempty_endFraming X
  obtain ⟨t, t', ht, ht', h⟩ := surfaceJoined_cylinder s
  have hcyl : ∀ {ν} (d : Framing (DefectBordism.cylinder X).complex
      (DefectBordism.cylinder X).inMap (DefectBordism.cylinder X).outMap μ ν) v,
      ι X ν v = value d (ι X μ v) := fun d v => by
    have h := hZ.2.2.1 _ _ _ _ (DefectBordism.cylinder X) d v
    rwa [DefectBordism.toHom_cylinder, Z.map_id] at h
  obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder X) μ μ
  have hmem : ∀ v, (mulEdge s (z s.label) ∘ₗ ι X μ) v ∈ LinearMap.range (ι X μ) := fun v => by
    rw [hZ.2.1 X μ _ d (DefectBordism.toHom_cylinder X), LinearMap.comp_apply, hcyl d v,
      ← value_mulEdge d ht ht' h]
    exact ⟨_, rfl⟩
  refine ⟨(LinearEquiv.ofInjective (ι X μ) (hZ.1 X μ)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (mulEdge s (z s.label) ∘ₗ ι X μ) hmem, fun ν v => ?_⟩
  obtain ⟨d'⟩ := nonempty_eulerFraming (DefectBordism.cylinder X) μ ν
  rw [hcyl d', hcyl d', ← value_mulEdge d' ht ht' h]
  exact congrArg (value d') (congrArg Subtype.val
    ((LinearEquiv.ofInjective (ι X μ) (hZ.1 X μ)).apply_symm_apply _))

/-- The action of central elements of the algebras of surfaces on the state space of an object, at
one of its edges. -/
def centralOp (s : SurfaceCell X.complex) :
    (∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier) →ₐ[k] Module.End k (Z.obj X) := by
  have hext : ∀ g h : Module.End k (Z.obj X), (∀ μ v, ι X μ (g v) = ι X μ (h v)) → g = h :=
    fun g h H => LinearMap.ext fun v =>
      hZ.1 X (nonempty_endFraming X).some (H _ v)
  have hspec := fun z => (exists_centralOp hZ s z).choose_spec
  refine AlgHom.ofLinearMap
    { toFun := fun z => (exists_centralOp hZ s z).choose
      map_add' := fun z w => hext _ _ fun μ v => ?_
      map_smul' := fun r z => hext _ _ fun μ v => ?_ }
    (hext _ _ fun μ v => ?_) fun z w => hext _ _ fun μ v => ?_
  · refine (hspec _ μ v).trans ((LinearMap.congr_fun (mulEdge_add s _ _) _).trans ?_)
    exact ((map_add (ι X μ) _ _).trans (congrArg₂ (· + ·) (hspec z μ v) (hspec w μ v))).symm
  · refine (hspec _ μ v).trans ((LinearMap.congr_fun (mulEdge_smul s r _) _).trans ?_)
    exact ((map_smul (ι X μ) r _).trans (congrArg (r • ·) (hspec z μ v))).symm
  · exact (hspec 1 μ v).trans (LinearMap.congr_fun (mulEdge_one s) _)
  · refine (hspec _ μ v).trans ((LinearMap.congr_fun (mulEdge_mul s _ _) _).trans ?_)
    exact ((hspec z μ _).trans (congrArg _ (hspec w μ v))).symm

theorem apply_centralOp (s : SurfaceCell X.complex)
    (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier) (μ) (v : Z.obj X) :
    ι X μ (centralOp hZ s z v) = mulEdge s (z s.label) (ι X μ v) :=
  (exists_centralOp hZ s z).choose_spec μ v

open Classical in
/-- The states that the central elements of the algebra of a surface make of the state `β`, acting
at one edge. -/
def pointInsertion (s : SurfaceCell X.complex) (β : Z.obj X) :
    Subalgebra.center k s.label.carrier →ₗ[k] Z.obj X :=
  LinearMap.applyₗ β ∘ₗ (centralOp hZ s).toLinearMap ∘ₗ
    LinearMap.single k (fun σ : SurfaceLabel k => Subalgebra.center k σ.carrier) s.label

open Classical in
theorem pointInsertion_eq (s : SurfaceCell X.complex) (β : Z.obj X)
    (c : Subalgebra.center k s.label.carrier) : pointInsertion hZ s β c = centralOp hZ s
      (Pi.single (M := fun σ : SurfaceLabel k => Subalgebra.center k σ.carrier) s.label c) β :=
  rfl

theorem apply_pointInsertion (s : SurfaceCell X.complex) (β : Z.obj X)
    (c : Subalgebra.center k s.label.carrier) (μ) :
    ι X μ (pointInsertion hZ s β c) = mulEdge s c (ι X μ β) := by
  classical
  refine (apply_centralOp hZ s _ μ β).trans (congrArg
    (fun c : Subalgebra.center k s.label.carrier => mulEdge s c (ι X μ β)) ?_)
  exact Pi.single_eq_same (M := fun σ : SurfaceLabel k => Subalgebra.center k σ.carrier) s.label c

theorem pointInsertion_one (s : SurfaceCell X.complex) (β : Z.obj X) :
    pointInsertion hZ s β 1 = β := by
  obtain ⟨μ⟩ := nonempty_endFraming X
  exact hZ.1 X μ ((apply_pointInsertion hZ s β 1 μ).trans (LinearMap.congr_fun (mulEdge_one s) _))

/-- **Naturality.**  A bordism takes the action at an edge of its incoming end to that at an edge of
its outgoing end on the same surface. -/
theorem map_centralOp {W : DefectBordism X Y} {s : SurfaceCell X.complex}
    {s' : SurfaceCell Y.complex} {t t' : SurfaceCell W.complex} (hs : s.cell.image W.inMap ⊆ t.cell)
    (hs' : s'.cell.image W.outMap ⊆ t'.cell) (h : SurfaceJoined W.complex ∅ t t')
    (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier) (v : Z.obj X) :
    (Z.map W.toHom).hom (centralOp hZ s z v) = centralOp hZ s' z ((Z.map W.toHom).hom v) := by
  obtain ⟨μ⟩ := nonempty_endFraming X
  obtain ⟨ν⟩ := nonempty_endFraming Y
  obtain ⟨d⟩ := nonempty_eulerFraming W μ ν
  refine hZ.1 Y ν ?_
  rw [apply_centralOp, hZ.2.2.1 _ _ _ _ W d, hZ.2.2.1 _ _ _ _ W d, apply_centralOp,
    value_mulEdge d hs hs' h]

end FurtherTheory.EulerRT
