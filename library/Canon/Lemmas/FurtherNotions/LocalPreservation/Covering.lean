/-
A local homeomorphism to an oriented manifold preserves exactly one orientation near the points.
-/
import Canon.Lemmas.Checks.TopManifold.OrientedCharts
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.PreservesOnOpen

/-!
# The orientation along a local homeomorphism

A covering, or any local homeomorphism `p : E → X` to an oriented manifold, may fold sheets
together.  It preserves orientation near the points: the local orientations of `X` come back along
`p`, and the orientation of `E` that they form is the only one which `p` preserves near every point.

## Main results

* `FurtherNotions.LocalPreservation.existsUnique_orientation_of_isLocalHomeomorph`.
-/

open AlgebraicTopology Set Topology TopManifold

universe u

namespace FurtherNotions.LocalPreservation

/-- A local homeomorphism brings classes of local homology back, through any neighbourhood. -/
private theorem exists_classes {n : ℕ} {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [T1Space A] [T1Space B] {π : A → B} (hπ : IsLocalHomeomorph π)
    (ν : ∀ y : B, homologyAlong ℤ ({y} : Set B) n) :
    ∃ μ : ∀ x : A, homologyAlong ℤ ({x} : Set A) n, ∀ (W : Type u) [TopologicalSpace W]
      (i : W → A) (hi : IsOpenEmbedding i) (hc : Continuous (π ∘ i))
      (hj : Function.Injective (π ∘ i)) (w : W) (α : homologyAlong ℤ ({w} : Set W) n),
      (homologyAlong.map ℤ (π ∘ i) hc hj w n).hom α = ν ((π ∘ i) w) ↔
        (homologyAlong.map ℤ i hi.continuous hi.injective w n).hom α = μ (i w) := by
  have h (x : A) : ∃ N : Set A, IsOpen N ∧ x ∈ N ∧ IsOpenEmbedding (π ∘ (Subtype.val : N → A)) := by
    obtain ⟨Φ, hx, rfl⟩ := hπ x
    exact ⟨Φ.source, Φ.open_source, hx, Φ.isOpenEmbedding_restrict⟩
  choose N hN hx he using h
  choose α hα using fun x => (homologyAlong.bijective_map ℤ _ (he x) ⟨x, hx x⟩ n).2 (ν (π x))
  refine ⟨fun x => (homologyAlong.map ℤ (Subtype.val : N x → A) continuous_subtype_val
    Subtype.val_injective ⟨x, hx x⟩ n).hom (α x), fun W _ i hi hc hj w β => ?_⟩
  -- the common part of `W` and the neighbourhood
  have hV : IsOpen (i ⁻¹' N (i w)) := (hN (i w)).preimage hi.continuous
  let V := {v : W // i v ∈ N (i w)}
  let j : V → W := Subtype.val
  have ho : IsOpenEmbedding j := hV.isOpenEmbedding_subtypeVal
  let k : V → N (i w) := fun v => ⟨i v.1, v.2⟩
  have hk : IsOpenEmbedding k := .of_comp _ (hN (i w)).isOpenEmbedding_subtypeVal (hi.comp ho)
  have : T1Space W := hi.isEmbedding.t1Space
  let v : V := ⟨w, hx (i w)⟩
  obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map ℤ j ho v n).2 β
  obtain ⟨δ, hδ⟩ := (homologyAlong.bijective_map ℤ k hk v n).2 (α (i w))
  have h1 := homologyAlong.map_map ℤ j ho.continuous ho.injective (π ∘ i) hc hj v n γ
  have h2 := homologyAlong.map_map ℤ k hk.continuous hk.injective (π ∘ Subtype.val)
    (he (i w)).continuous (he (i w)).injective v n δ
  have h3 := homologyAlong.map_map ℤ j ho.continuous ho.injective i hi.continuous hi.injective v n γ
  have h4 := homologyAlong.map_map ℤ k hk.continuous hk.injective Subtype.val
    continuous_subtype_val Subtype.val_injective v n δ
  rw [hδ] at h2 h4
  have key : γ = δ ↔ (homologyAlong.map ℤ (π ∘ i) hc hj w n).hom
      ((homologyAlong.map ℤ j ho.continuous ho.injective v n).hom γ) = ν ((π ∘ i) w) := by
    constructor
    · rintro rfl
      exact h1.trans (h2.symm.trans (hα (i w)))
    · intro h
      exact (homologyAlong.bijective_map ℤ _ ((he (i w)).comp hk) v n).1
        (h1.symm.trans (h.trans ((hα (i w)).symm.trans h2)))
  refine key.symm.trans ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact h3.trans h4.symm
  · exact (homologyAlong.bijective_map ℤ _ (hi.comp ho) v n).1 (h3.symm.trans (h.trans h4))

variable {n : ℕ} {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] [T2Space X]

/-- **A local homeomorphism to an oriented manifold preserves exactly one orientation** near the
points. -/
theorem existsUnique_orientation_of_isLocalHomeomorph {p : E → X} (hp : IsLocalHomeomorph p)
    (o' : Orientation n X) :
    ∃! o : Orientation n E, ∀ e, ∃ V, IsOpen V ∧ e ∈ V ∧ o.PreservesOn o' p V := by
  have hB := Checks.isOpen_manifoldInterior_of_orientation o'
  have hI (e : E) : p e ∈ manifoldInterior n X ↔ e ∈ manifoldInterior n E := by
    obtain ⟨Φ, he, rfl⟩ := hp e
    have hΦ := Φ.open_source.isOpenEmbedding_subtypeVal
    exact ⟨fun h _ hb => h ((mem_boundary_iff_of_isOpenEmbedding Φ.isOpenEmbedding_restrict
        ⟨e, he⟩).2 ((mem_boundary_iff_of_isOpenEmbedding hΦ ⟨e, he⟩).1 hb)),
      fun h _ hb => h ((mem_boundary_iff_of_isOpenEmbedding hΦ ⟨e, he⟩).2
        ((mem_boundary_iff_of_isOpenEmbedding Φ.isOpenEmbedding_restrict ⟨e, he⟩).1 hb))⟩
  have hA : IsOpen (manifoldInterior n E) :=
    (Set.ext hI : p ⁻¹' manifoldInterior n X = _) ▸ hB.preimage hp.continuous
  let π : ↥(manifoldInterior n E) → ↥(manifoldInterior n X) := fun x => ⟨p x, (hI x).2 x.2⟩
  have hπ : IsLocalHomeomorph π := .of_comp (g := Subtype.val)
    (hp.comp hA.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    hB.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨μ, hμ⟩ := exists_classes hπ fun y => (o'.toFun y).val
  -- preservation near the points is read at the classes
  have key (o : Orientation n E) :
      (∀ e, ∃ V, IsOpen V ∧ e ∈ V ∧ o.PreservesOn o' p V) ↔ ∀ x, (o.toFun x).val = μ x := by
    constructor
    · intro h x
      obtain ⟨V, hV, hxV, hP⟩ := h x
      obtain ⟨hm, hc, hi, hα⟩ := (Orientation.preservesOn_iff_of_isOpen hV).1 hP
      obtain ⟨α, hα, hfα⟩ := hα ⟨x, hxV⟩
      exact hα.symm.trans ((hμ _ Subtype.val
        (hV.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal hc hi ⟨x, hxV⟩ α).1 hfα)
    · intro h e
      obtain ⟨Φ, he, hΦ⟩ := hp e
      have hV := (Φ.open_source.preimage (continuous_subtype_val (p := (· ∈ manifoldInterior n E)))
        ).isOpenEmbedding_subtypeVal
      have hc := hπ.continuous.comp hV.continuous
      have hi : Function.Injective (π ∘ (Subtype.val :
          {x : ↥(manifoldInterior n E) // (x : E) ∈ Φ.source} → _)) := fun x y hxy =>
        Subtype.ext (Subtype.ext (Φ.injOn x.2 y.2 (hΦ ▸ congrArg Subtype.val hxy)))
      refine ⟨Φ.source, Φ.open_source, he, (Orientation.preservesOn_iff_of_isOpen Φ.open_source).2
        ⟨fun x _ => (hI x).2 x.2, hc, hi, fun x => ?_⟩⟩
      obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hV x n).2 (o.toFun x.1).val
      exact ⟨α, hα, (hμ _ Subtype.val hV hc hi x α).2 (hα.trans (h x.1))⟩
  -- the interior of `X` has charts
  have hch (y : ↥(manifoldInterior n X)) :
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n X) (EuclideanSpace ℝ (Fin n)),
        y ∈ e.source := by
    obtain ⟨e, hy, -⟩ := o'.locally_consistent y
    exact ⟨e, hy⟩
  choose e he using hch
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(manifoldInterior n X) :=
    ⟨range e, e, he, mem_range_self⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) ↥(manifoldInterior n X)
  have hν : IsLocallyConsistent ℤ n fun y => (o'.toFun y).val := fun y => by
    obtain ⟨e, hy, het, r, hr, z, -, hz⟩ := o'.locally_consistent y
    exact ⟨e.symm '' Metric.ball (e y) r,
      e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
      ⟨e y, Metric.mem_ball_self hr, e.left_inv hy⟩, z, hz⟩
  have hloc (x : ↥(manifoldInterior n E)) : Submodule.span ℤ {μ x} = ⊤ ∧
      ∃ U : Set ↥(manifoldInterior n E), IsOpen U ∧ x ∈ U ∧ ∃ z : homologyAlong ℤ U n,
        ∀ y (hy : y ∈ U), (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom z = μ y := by
    obtain ⟨Φ, hx, hΦ⟩ := hπ x
    let i : Φ.source → ↥(manifoldInterior n E) := Subtype.val
    have hi : IsOpenEmbedding i := Φ.open_source.isOpenEmbedding_subtypeVal
    have hi' : IsOpenEmbedding (π ∘ i) := hΦ ▸ Φ.isOpenEmbedding_restrict
    obtain ⟨α, hα⟩ := homologyAlong.exists_map_eq (R := ℤ) (π ∘ i) hi' fun y => (o'.toFun y).val
    have hαμ (w : Φ.source) := (hμ _ i hi hi'.continuous hi'.injective w (α w)).1 (hα w)
    refine ⟨?_, (hν.of_map_eq _ hi' hα).exists_of_map_eq i hi hαμ ⟨x, hx⟩⟩
    refine (congrArg (fun z => Submodule.span ℤ {z}) (hαμ ⟨x, hx⟩)).symm.trans
      ((span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ i hi ⟨x, hx⟩ n) _).2
        ((span_singleton_apply_eq_top_iff _
          (homologyAlong.bijective_map ℤ _ hi' ⟨x, hx⟩ n) _).1 ?_))
    rw [hα]
    exact (o'.toFun _).span_eq_top
  let o : Orientation n E := ⟨fun x => ⟨μ x, (hloc x).1⟩, fun x => by
    obtain ⟨Φ, hx, -⟩ := hπ x
    obtain ⟨Ψ, hxΨ, hΨ⟩ := exists_chart_target_eq_univ (Φ.trans (e (Φ x)))
      (x := x) ⟨hx, he (Φ x)⟩
    obtain ⟨r, hr, z, hz, hzμ⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
      (fun x => (hloc x).2) (fun x => (hloc x).1) Ψ hxΨ
    exact ⟨Ψ, hxΨ, hΨ, r, hr, z, hz, hzμ⟩⟩
  refine ⟨o, (key o).2 fun _ => rfl, fun o₁ h₁ => ?_⟩
  have h : ∀ x, (o₁.toFun x).val = (o.toFun x).val := (key o₁).1 h₁
  have hext {x : ↥(manifoldInterior n E)} {a b : LocalOrientation ℤ n _ x}
      (hab : a.val = b.val) : a = b := by
    cases a
    cases hab
    rfl
  obtain ⟨f, hf⟩ := o₁
  obtain rfl : f = o.toFun := funext fun x => hext (h x)
  rfl

end FurtherNotions.LocalPreservation
