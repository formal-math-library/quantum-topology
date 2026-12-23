import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.CircleSlice
import Canon.Lemmas.FurtherNotions.FramedPoints.SliceCurve

/-!
# The signed number of points of a framed bordism of dimension three

A point of a framed bordism of dimension three at heights inside three intervals counts `1` when the
frame there has the orientation of the box and `-1` otherwise.  The signed number of these points
does not depend on the heights.  Where the first height stays in one interval the points move with
the heights and with the parameter of a family, and their signs do not change; the first height is
moved to another interval along the slices.

## Main definitions and results

* `HigherBord.GraphInf.detPoints`: the points of a sign, in terms of the graph of the frames.
* `HigherBord.StrSimplex.ncard_detFibre_eq`: in a family with one interval in the first direction
  the numbers of points of either sign are constant.
* `HigherBord.StrSimplex.detCount_eq`: the signed number of points is the same at all heights.
-/

open Bundle Matrix Set

noncomputable section

namespace HigherBord

/-- The points of a graph at the heights `t` over the parameter `s` at which the box coordinates,
read in the frame, have a determinant of the sign `b`. -/
def GraphInf.detPoints {l : ℕ}
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l))
    (t : Fin 3 → ℝ) (s : ExtSimplex l) (b : Bool) : Set (TotalInf 3 l) :=
  {y | y.2.1 = t ∧ y.2.2 = s ∧ (∃ z ∈ G, z.1.1 = y) ∧ ∃ a : Fin 3 → Fin 3 → ℝ,
    (∀ z ∈ G, z.1.1 = y → ∀ i, a i ⬝ᵥ (z.2.2 : EuclideanSpace ℝ (Fin 3)).ofLp = z.1.2.2 i) ∧
      HasSign b (a 0 ⬝ᵥ a 1 ⨯₃ a 2)}

/-- Cutting a graph down to a set of heights and parameters does not change its points there. -/
theorem GraphInf.detPoints_inter {l : ℕ}
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l))
    {B : Set ((Fin 3 → ℝ) × ExtSimplex l)} {t : Fin 3 → ℝ} {s : ExtSimplex l} (h : (t, s) ∈ B)
    (b : Bool) : GraphInf.detPoints (G ∩ {z | z.1.1.2 ∈ B}) t s b = GraphInf.detPoints G t s b := by
  ext y
  refine and_congr_right fun ht => and_congr_right fun hs => ?_
  have hB : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
      3 l, z.1.1 = y → z.1.1.2 ∈ B := fun z hz => by
    rw [hz, show y.2 = (t, s) from Prod.ext ht hs]
    exact h
  exact and_congr ⟨fun ⟨z, hz, hzy⟩ => ⟨z, hz.1, hzy⟩, fun ⟨z, hz, hzy⟩ => ⟨z, ⟨hz, hB z hzy⟩, hzy⟩⟩
    (exists_congr fun a => and_congr_left fun _ =>
      ⟨fun h z hz hzy => h z ⟨hz, hB z hzy⟩ hzy, fun h z hz hzy => h z hz.1 hzy⟩)

namespace StrSimplex

variable {r l : ℕ} {k : Fin 3 → ℕ}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l}

/-- In a family with one interval in the first direction the numbers of points of either sign do not
depend on the heights and the parameter. -/
theorem ncard_detFibre_eq (hk : k 0 = 0) {t t' : Fin 3 → ℝ} {s s' : ExtSimplex l}
    (ht : ∀ i, t i ∈ Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s))
    (ht' : ∀ i, t' i ∈ Ioo ((σ.I i).a 0 s') ((σ.I i).b (Fin.last _) s')) (b : Bool) :
    (σ.detFibre t s b).ncard = (σ.detFibre t' s' b).ncard := by
  obtain ⟨h, ⟨H⟩⟩ := σ.exists_homeomorph_cutSlice (i₀ := 0) hk
    (fun i hi => absurd hi (Fin.not_lt_zero i)) (fun i _ => ht i) (fun i _ => ht' i)
  have hne : ∀ x : σ.M, σ.boxDet x ≠ 0 := fun x => by
    obtain ⟨h₁, h₂⟩ := σ.subset_box x.1 x.2 0
    refine boxDet_ne_zero (m := 0) h₁.le ?_
    rw [show (0 : Fin (k 0 + 1)) = Fin.last (k 0) from Fin.ext hk.symm]
    exact h₂.le
  have hmem : ∀ {t : Fin 3 → ℝ} {s : ExtSimplex l} {x : σ.M}, x ∈ σ.cutSlice 0 t s ↔
      x.1.2.1 = t ∧ x.1.2.2 = s := fun {t s x} =>
    ⟨fun hx => ⟨funext fun i => hx.2 i (Fin.zero_le i), hx.1⟩,
      fun hx => ⟨hx.2, fun i _ => congrFun hx.1 i⟩⟩
  -- the sign does not change along the motion
  have hsign : ∀ x : σ.cutSlice 0 t s, HasSign b (σ.boxDet (h x)) ↔ HasSign b (σ.boxDet x) := by
    intro x
    let f : unitInterval → ℝ := fun τ => σ.boxDet (H (τ, x))
    have hf : Continuous f := continuous_boxDet.comp (H.continuous.comp (by fun_prop))
    have h0 : f 0 = σ.boxDet x := congrArg σ.boxDet (H.apply_zero x)
    have h1 : f 1 = σ.boxDet (h x) := congrArg σ.boxDet (H.apply_one x)
    have hno : ∀ τ τ', f τ ≤ 0 → 0 ≤ f τ' → False := fun τ τ' hτ hτ' => by
      obtain ⟨τ'', h⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨τ, hτ⟩ ⟨τ', hτ'⟩
      exact hne _ h
    rw [← h0, ← h1]
    cases b
    · exact ⟨fun h => not_le.1 fun h' => hno 1 0 (le_of_lt h) h',
        fun h => not_le.1 fun h' => hno 0 1 (le_of_lt h) h'⟩
    · exact ⟨fun h => not_le.1 fun h' => hno 0 1 h' (le_of_lt h),
        fun h => not_le.1 fun h' => hno 1 0 h' (le_of_lt h)⟩
  refine ncard_congr (fun x hx => (h ⟨x, hmem.2 ⟨hx.1, hx.2.1⟩⟩).1) (fun x hx => ?_)
    (fun x y hx hy hxy => ?_) fun y hy => ?_
  · obtain ⟨h₁, h₂⟩ := hmem.1 (h ⟨x, hmem.2 ⟨hx.1, hx.2.1⟩⟩).2
    exact ⟨h₁, h₂, (hsign _).2 hx.2.2⟩
  · exact congrArg Subtype.val (h.injective (Subtype.ext hxy))
  · let y' : σ.cutSlice 0 t' s' := ⟨y, hmem.2 ⟨hy.1, hy.2.1⟩⟩
    obtain ⟨h₁, h₂⟩ := hmem.1 (h.symm y').2
    have he : h (h.symm y') = y' := h.apply_symm_apply y'
    exact ⟨h.symm y', ⟨h₁, h₂, (hsign _).1 (by rw [he]; exact hy.2.2)⟩, congrArg Subtype.val he⟩

/-- The points of the graph of a family are those of the family. -/
theorem detPoints_graphInf (t : Fin 3 → ℝ) (s : ExtSimplex l) (b : Bool) :
    GraphInf.detPoints σ.graphInf t s b = (fun x : σ.M => x.1.toInf) '' σ.detFibre t s b := by
  ext y
  constructor
  · rintro ⟨ht, hs, ⟨z, ⟨q, rfl⟩, rfl⟩, a, ha, hsign⟩
    have h : ∀ i, a i = σ.frameCovec i ⟨q.1.1, q.2.1⟩ := fun i =>
      eq_frameCovec_of_graphInf fun z hz hzq => ha z hz hzq i
    rw [h, h, h] at hsign
    exact ⟨⟨q.1.1, q.2.1⟩, ⟨ht, hs, hsign⟩, rfl⟩
  · rintro ⟨x, ⟨ht, hs, hsign⟩, rfl⟩
    exact ⟨ht, hs, ⟨_, ⟨⟨(x.1, 0), x.2, Submodule.zero_mem _⟩, rfl⟩, rfl⟩,
      fun i => σ.frameCovec i x,
      fun z hz hzx i => frameCovec_dotProduct_of_mem_graphInf hz hzx, hsign⟩

/-- The graph of a family has as many points as the family. -/
theorem ncard_detPoints (t : Fin 3 → ℝ) (s : ExtSimplex l) (b : Bool) :
    (GraphInf.detPoints σ.graphInf t s b).ncard = (σ.detFibre t s b).ncard := by
  rw [detPoints_graphInf]
  exact ncard_image_of_injective _ fun x y h => Subtype.ext (Total.toInf_injective h)

variable {k' : Fin 3 → ℕ}

/-- Cutting a family down to a smaller box does not change its points in this box. -/
theorem ncard_detFibre_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) {t : Fin 3 → ℝ}
    {s : ExtSimplex l} (h : (t, s) ∈ boxFamily (σ.reindex g).I) (b : Bool) :
    ((σ.reindex g).detFibre t s b).ncard = (σ.detFibre t s b).ncard := by
  rw [← ncard_detPoints, ← ncard_detPoints, graphInf_reindex]
  exact congrArg ncard (GraphInf.detPoints_inter _ h b)

end StrSimplex

/-- **The signed number of points of a framed bordism** is the same at all heights that lie in
intervals. -/
theorem StrSimplex.detCount_eq {r : ℕ} {k : Fin 3 → ℕ}
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k 0)
    {t t' : Fin 3 → ℝ} {j j' : ∀ i, Fin (k i + 1)}
    (h : ∀ i, t i ∈ Ioo ((σ.I i).a (j i) (ExtSimplex.vertex 0))
      ((σ.I i).b (j i) (ExtSimplex.vertex 0)))
    (h' : ∀ i, t' i ∈ Ioo ((σ.I i).a (j' i) (ExtSimplex.vertex 0))
      ((σ.I i).b (j' i) (ExtSimplex.vertex 0))) : σ.detCount t = σ.detCount t' := by
  have hbox : ∀ {i : Fin 3} {j : Fin (k i + 1)} {u : ℝ},
      u ∈ Ioo ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0)) →
        u ∈ Ioo ((σ.I i).a 0 (ExtSimplex.vertex 0))
          ((σ.I i).b (Fin.last _) (ExtSimplex.vertex 0)) :=
    fun hu => ⟨((σ.I _).a_mono 0 _ (Fin.zero_le _) _).trans_lt hu.1,
      hu.2.trans_le ((σ.I _).b_mono _ _ (Fin.le_last _) _)⟩
  let u : Fin 3 → ℝ := ![t' 0, t 1, t 2]
  refine (σ.detCount_eq_of_slice (t' := u) (fun i => hbox (h i)) (h 0) (h' 0) (h 1)
    rfl rfl).trans ?_
  -- the two heights in the first direction lie in one interval
  let k' : Fin 3 → ℕ := Fin.cons 0 fun i => k i.succ
  let g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1) :=
    Fin.cases (OrderHom.const _ (j' 0)) fun i => OrderHom.id
  have hg : ∀ v : Fin 3 → ℝ, v 0 = t' 0 → (∀ i, v i = t i ∨ v i = t' i) →
      (v, ExtSimplex.vertex 0) ∈ boxFamily (σ.reindex g).I := by
    intro v hv0 hv i
    refine Fin.cases ?_ (fun i => ?_) i
    · show v 0 ∈ Ioo ((σ.I 0).a (j' 0) _) ((σ.I 0).b (j' 0) _)
      rw [hv0]
      exact h' 0
    · show v i.succ ∈ Ioo ((σ.I i.succ).a 0 _) ((σ.I i.succ).b (Fin.last _) _)
      obtain hi | hi := hv i.succ
      · exact hi ▸ hbox (h _)
      · exact hi ▸ hbox (h' _)
  have h₁ := hg u rfl (Fin.forall_fin_succ.2 ⟨.inr rfl, Fin.forall_fin_two.2 ⟨.inl rfl, .inl rfl⟩⟩)
  have h₂ := hg t' rfl fun i => .inr rfl
  have key := fun b => (ncard_detFibre_reindex g h₁ b).symm.trans
    ((ncard_detFibre_eq (σ := σ.reindex g) rfl h₁ h₂ b).trans (ncard_detFibre_reindex g h₂ b))
  rw [detCount, detCount, key, key]

end HigherBord
