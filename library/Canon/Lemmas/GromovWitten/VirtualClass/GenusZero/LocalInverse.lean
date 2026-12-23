/-
Charts of orbifolds without automorphisms along local homeomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart

/-!
# Charts and local homeomorphisms

A chart with the trivial group, followed by a local inverse of a map, is a chart.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_of_injOn`
-/

open Function Set Topology Metric

noncomputable section

namespace StableMappingClass.Moduli.OrbifoldChart

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chart map of a chart with the trivial group is injective. -/
theorem injOn_toFun (c : OrbifoldChart d X) [Subsingleton c.G] : InjOn c.toFun c.source :=
  fun v hv w hw h => by
    obtain ⟨γ, rfl⟩ := (c.eq_iff v hv w hw).1 h
    rw [Subsingleton.elim γ 1, map_one]
    rfl

/-- **A chart with the trivial group, followed by a local inverse** of a map `p`. -/
theorem exists_of_injOn (c : OrbifoldChart d X) [Subsingleton c.G] {p : Y → X} (hp : Continuous p)
    {O : Set Y} (hO : IsOpen O) (hinj : InjOn p O) (hopen : ∀ U ⊆ O, IsOpen U → IsOpen (p '' U))
    {y : Y} (hy : y ∈ O) (h0 : c.toFun 0 = p y) :
    ∃ c' : OrbifoldChart d Y, Subsingleton c'.G ∧ c'.toFun 0 = y ∧ c'.source ⊆ c.source ∧
      c'.target ⊆ O ∧ ∀ v ∈ c'.source, p (c'.toFun v) = c.toFun v := by
  have hemb : IsOpenEmbedding (p ∘ Subtype.val : O → X) :=
    .of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
      (injOn_iff_injective.1 hinj) fun U hU => by
        rw [image_comp]
        exact hopen _ (Subtype.coe_image_subset O U) (hO.isOpenMap_subtype_val U hU)
  have : Nonempty O := ⟨⟨y, hy⟩⟩
  let e := hemb.toOpenPartialHomeomorph
  have hes : e.source = univ := hemb.toOpenPartialHomeomorph_source
  have het : e.target = range (p ∘ Subtype.val : O → X) := hemb.toOpenPartialHomeomorph_target
  have hz : (0 : Fin d → ℂ) ∈ c.source ∩ c.toFun ⁻¹' e.target :=
    ⟨c.zero_mem, het ▸ ⟨⟨y, hy⟩, h0.symm⟩⟩
  obtain ⟨r, hr, hb⟩ := isOpen_iff.1
    (c.continuousOn.isOpen_inter_preimage c.isOpen_source e.open_target) 0 hz
  have hact (γ : c.G) (v : Fin d → ℂ) : c.act γ v = v := by
    rw [Subsingleton.elim γ 1, map_one]
    rfl
  have hpe (v : Fin d → ℂ) (hv : v ∈ ball (0 : Fin d → ℂ) r) :
      p (e.symm (c.toFun v)) = c.toFun v := e.right_inv (hb hv).2
  refine ⟨{ G := c.G
            act := c.act
            source := ball 0 r
            isOpen_source := isOpen_ball
            convex_source := convex_ball 0 r
            zero_mem := mem_ball_self hr
            act_mem := fun γ v hv => (hact γ v).symm ▸ hv
            toFun := fun v => e.symm (c.toFun v)
            continuousOn := continuous_subtype_val.comp_continuousOn
              (e.continuousOn_symm.comp (c.continuousOn.mono fun v hv => (hb hv).1)
                fun v hv => (hb hv).2)
            isOpen_image := fun U hU hUo => ?_
            eq_iff := fun v hv w hw => ?_ }, (inferInstance : Subsingleton c.G), ?_,
    fun v hv => (hb hv).1, ?_, hpe⟩
  · have h1 : (fun v => ((e.symm (c.toFun v) : O) : Y)) '' U =
        Subtype.val '' (e.symm '' (c.toFun '' U)) := by
      rw [image_image, image_image]
    rw [h1]
    exact hO.isOpenMap_subtype_val _ (e.symm.isOpen_image_of_subset_source
      (c.isOpen_image U (fun v hv => (hb (hU hv)).1) hUo) (image_subset_iff.2 fun v hv =>
        (hb (hU hv)).2))
  · refine ⟨fun h => (c.eq_iff v (hb hv).1 w (hb hw).1).1 ?_, ?_⟩
    · rw [← hpe v hv, ← hpe w hw]
      exact congrArg p h
    · rintro ⟨γ, rfl⟩
      rw [hact]
  · change ((e.symm (c.toFun 0) : O) : Y) = y
    rw [h0]
    exact congrArg Subtype.val (e.left_inv (x := ⟨y, hy⟩) (hes ▸ mem_univ _))
  · rintro _ ⟨v, -, rfl⟩
    exact Subtype.prop _

end StableMappingClass.Moduli.OrbifoldChart
