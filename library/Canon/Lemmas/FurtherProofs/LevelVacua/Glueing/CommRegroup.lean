/-
Tensors of sewing at two pairs of points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRegroup
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.CommRelabel
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.CommTensor
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Pushforward
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Double sewing

The tensors of double sewing put the sewing elements of both glueings at the two pairs of points
of the surface which is glued.  They do not depend on the order of the two glueings.

## Main definitions

* `LevelVacua.IsUnder`: compatible tensors of one label.
* `LevelVacua.doubleTensor`: the tensors.

## Main results

* `LevelVacua.moduleCast_eq_of_isUnder`: the two orders agree off the pairs.
* `LevelVacua.relabelTensor_doubleTensor`: the order does not matter.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB BordismB.MarkedSurface CFT FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData}

/-- The inverse of a cast is the cast back. -/
theorem moduleCast_symm_eq {w w' : D.Label} (h : w = w') :
    (moduleCast D h).symm = moduleCast D h.symm := by
  subst h
  rfl

variable {m : ℕ}

/-- The tensor `u` of the surface which is glued agrees with `u'` off the pair. -/
def IsUnder {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} (G : S.Glueing p q g S')
    (l : S'.points → D.Label) (μ : D.Label) (u' : ∀ i, D.module (pointWeight (m := m) D l i))
    (u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i)) : Prop :=
  (∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
    moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y))
      (G.label_collapse l μ y x hx) (u (Sum.inl x)) =
        u' (Sum.inl y)) ∧
  ∀ k, u (Sum.inr k) = u' (Sum.inr k)

variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

attribute [local instance 2000] Classical.decEq

/-- The tensor of degrees `i.1` of the node of `G₁₂` and `i.2` of that of `G₁`, put into `u`. -/
def doubleTensor (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (ha : G₁.collapse a₁ = a)
    (hb : G₁.collapse b₁ = b) (γ : SewingFamily D) (l : S₁₂.points → D.Label) (ν μ : D.Label)
    (i : ℤ × ℤ) (u : ∀ n, D.module (pointWeight (m := m) D (G₁.label (G₁₂.label l ν) μ) n)) :
    StateSpace D (G₁.label (G₁₂.label l ν) μ) m :=
  insertTwoPairs (inl_ne_inl_of_collapse G₁ G₁₂ ha hb)
    (fun e => G₁.isGlueingMap.1 (Sum.inl_injective e)) (pairsDisjoint_of_collapse G₁ ha hb) u
    (underPair G₁ (G₁₂.label l ν) μ ha hb (sewingElementAt G₁₂ γ l ν i.1))
    (sewingElementAt G₁ γ (G₁₂.label l ν) μ i.2)

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂} {l : S₁₂.points → D.Label} {γ : SewingFamily D}

/-- Tensors under one tensor in the two orders agree off the two pairs. -/
theorem moduleCast_eq_of_isUnder (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y)) {ν μ : D.Label}
    (hlab : ∀ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x)
    {u' : ∀ i, D.module (pointWeight (m := m) D l i)}
    {u₁ : ∀ i, D.module (pointWeight (m := m) D (G₁₂.label l ν) i)}
    {u : ∀ i, D.module (pointWeight (m := m) D (G₁.label (G₁₂.label l ν) μ) i)}
    {u₂ : ∀ i, D.module (pointWeight (m := m) D (G₂₁.label l μ) i)}
    {v : ∀ i, D.module (pointWeight (m := m) D (G₂.label (G₂₁.label l μ) ν) i)}
    (h₁₂ : IsUnder G₁₂ l ν u' u₁) (h₁ : IsUnder G₁ (G₁₂.label l ν) μ u₁ u)
    (h₂₁ : IsUnder G₂₁ l μ u' u₂) (h₂ : IsUnder G₂ (G₂₁.label l μ) ν u₂ v) (n : PointIndex S m)
    (hna : n ≠ Sum.inl a) (hnb : n ≠ Sum.inl b) (hnp : n ≠ Sum.inl p) (hnq : n ≠ Sum.inl q) :
    moduleCast D (pointWeight_relabel hlab n) (v n) = u n := by
  rcases n with x | k
  · obtain ⟨z, hz, hzx⟩ := G₁.bijOn_collapse.surjOn
      (show (x : S.surface.carrier) ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _)
        from by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun e => hnp (congrArg Sum.inl (Subtype.ext e)),
            fun e => hnq (congrArg Sum.inl (Subtype.ext e))⟩)
    let z₁ : S₁.points := ⟨z, (G₁.mem_points_iff z).2 ⟨hz, hzx ▸ x.2⟩⟩
    obtain ⟨y, hy, hyz⟩ := G₁₂.bijOn_collapse.surjOn
      (show z ∈ ({(a₁ : S₁.surface.carrier), (b₁ : S₁.surface.carrier)}ᶜ : Set _) from by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        constructor <;> rintro rfl
        · exact hna (congrArg Sum.inl (Subtype.ext (hzx.symm.trans ha)))
        · exact hnb (congrArg Sum.inl (Subtype.ext (hzx.symm.trans hb))))
    let y' : S₁₂.points := ⟨y, (G₁₂.mem_points_iff y).2 ⟨hy, hyz ▸ z₁.2⟩⟩
    let w : S₂.points :=
      ⟨G₂₁.collapse y, ((G₂₁.mem_points_iff _).1 y'.2).2⟩
    have hw : G₂.collapse w = x := by
      rw [← hzx, ← hyz]
      exact (hG y hy (hyz ▸ hz)).symm
    have e₁ := h₁₂.1 y' z₁ hyz
    have e₂ := h₁.1 z₁ x hzx
    have e₃ := h₂₁.1 y' w rfl
    have e₄ := h₂.1 w x hw
    rw [← e₂] at e₁
    rw [← e₄, ← e₁] at e₃
    erw [moduleCast_trans, moduleCast_trans] at e₃
    apply (moduleCast D ((G₁.label_collapse (G₁₂.label l ν) μ z₁ x hzx).trans
      (G₁₂.label_collapse l ν y' z₁ hyz))).injective
    erw [moduleCast_trans]
    exact e₃
  · erw [h₂.2 k, h₂₁.2 k, h₁.2 k, h₁₂.2 k]
    rfl

/-- **The double tensors do not depend on the order.** -/
theorem relabelTensor_doubleTensor (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b)
    (hp : G₂.collapse p₂ = p) (hq : G₂.collapse q₂ = q) {ν μ : D.Label}
    (hlab : ∀ x, G₂.label (G₂₁.label l μ) ν x = G₁.label (G₁₂.label l ν) μ x)
    {u : ∀ i, D.module (pointWeight (m := m) D (G₁.label (G₁₂.label l ν) μ) i)}
    {v : ∀ i, D.module (pointWeight (m := m) D (G₂.label (G₂₁.label l μ) ν) i)}
    (hv : ∀ n, n ≠ Sum.inl a → n ≠ Sum.inl b → n ≠ Sum.inl p → n ≠ Sum.inl q →
      moduleCast D (pointWeight_relabel hlab n) (v n) = u n) (i j : ℤ) :
    relabelTensor hlab (doubleTensor G₂ G₂₁ hp hq γ l μ ν (i, j) v) =
      doubleTensor G₁ G₁₂ ha hb γ l ν μ (j, i) u := by
  have hd' := pairsDisjoint_of_collapse (m := m) G₁ ha hb
  have hd : PairsDisjoint (Sum.inl p : PointIndex S m) (Sum.inl q) (Sum.inl a) (Sum.inl b) :=
    pairsDisjoint_of_collapse (m := m) G₂ hp hq
  refine map_insertTwoPairs_eq (fun n => (moduleCast D (pointWeight_relabel hlab n)).toLinearMap)
    _ _ hd hd' (fun n h1 h2 h3 h4 => hv n h3 h4 h1 h2) ?_ ?_
  · simp only [underPair, sewingElementAt, moduleCast_symm_eq]
    erw [map_moduleCast_trans, map_moduleCast_trans]
    rfl
  · simp only [underPair, sewingElementAt, moduleCast_symm_eq]
    erw [map_moduleCast_trans, map_moduleCast_trans]
    rfl

end LevelVacua

end
