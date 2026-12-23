/-
A link cobordism with a cylinder beside it.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.LinkUnion

/-!
# Cobordisms with a cylinder beside them

A link cobordism whose levels never meet a link gives, with the cylinder over that link, a
cobordism between the unions.

## Main definitions and results

* `Knot.LinkCobordism.beside`: the union.
* `Knot.LinkCobordism.IsotopicB.of_forall_exists_chart`: two cobordisms with one carrier and a
  common positive chart at every point are isotopic.
* `Knot.LinkCobordism.beside_stack_isotopicB`: a stack of unions is the union of the stack.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {n₀ n₁ n₂ m : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Near and below height `0` the levels of a cobordism are its first link; near and above height
`1` its second one. -/
theorem LinkCobordism.exists_mem_carrier_of_apply (S : LinkCobordism L₀ L₁) :
    (∀ i s, ∃ t, (L₀ i s, t) ∈ S.carrier) ∧ ∀ i s, ∃ t, (L₁ i s, t) ∈ S.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨δ, hδ, ht⟩ := S.top'
  exact ⟨fun i s => ⟨0, ((hb 0 hε).1 _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)⟩,
    fun i s => ⟨1, ((ht 1 (by linarith)).1 _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)⟩⟩

namespace LinkCobordism

variable (S : LinkCobordism L₀ L₁) (K)

/-- The levels of the cobordism do not meet the link. -/
def AvoidsLink : Prop := ∀ p ∈ S.carrier, p.1 ∉ K.carrier

variable {S K}

theorem AvoidsLink.disjoint_left (h : S.AvoidsLink K) :
    ∀ i j s t, L₀ i s ≠ K j t := fun i j s t e =>
  let ⟨_, hu⟩ := S.exists_mem_carrier_of_apply.1 i s
  h _ hu (Set.mem_iUnion.2 ⟨j, t, e.symm⟩)

theorem AvoidsLink.disjoint_right (h : S.AvoidsLink K) :
    ∀ i j s t, L₁ i s ≠ K j t := fun i j s t e =>
  let ⟨_, hu⟩ := S.exists_mem_carrier_of_apply.2 i s
  h _ hu (Set.mem_iUnion.2 ⟨j, t, e.symm⟩)

open Classical in
/-- The pair of forms of a cobordism and a cylinder beside it. -/
def besideCoframe (S : LinkCobordism L₀ L₁)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if p.1 ∈ K.carrier then collarCoframe (K.velocityAt p.1) else S.coframe p

theorem besideCoframe_of_mem {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.1 ∈ K.carrier) :
    besideCoframe S K p = collarCoframe (K.velocityAt p.1) := if_pos hp

theorem besideCoframe_of_notMem {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.1 ∉ K.carrier) :
    besideCoframe S K p = S.coframe p := if_neg hp

theorem isClosed_preimage_carrier :
    IsClosed {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ K.carrier} :=
  K.isClosed_carrier.preimage continuous_fst

/-- The carrier of a cobordism is closed. -/
theorem isClosed_carrier' (S : LinkCobordism L₀ L₁) : IsClosed S.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨δ, hδ, ht⟩ := S.top'
  have h : S.carrier =
      S.surface ∪ L₀.carrier ×ˢ Set.Iic (0 : ℝ) ∪ L₁.carrier ×ˢ Set.Ici (1 : ℝ) := by
    ext ⟨x, t⟩
    constructor
    · intro hp
      rcases le_or_gt t 0 with h0 | h0
      · exact .inl (.inr ⟨((hb t (by linarith)).1 x).1 hp, h0⟩)
      rcases le_or_gt 1 t with h1 | h1
      · exact .inr ⟨((ht t (by linarith)).1 x).1 hp, h1⟩
      · exact .inl (.inl ⟨hp, h0.le, h1.le⟩)
    · rintro ((hp | ⟨hx, h0⟩) | ⟨hx, h1⟩)
      · exact hp.1
      · exact ((hb t (lt_of_le_of_lt h0 hε)).1 x).2 hx
      · exact ((ht t (lt_of_lt_of_le (by linarith) (Set.mem_Ici.1 h1))).1 x).2 hx
  rw [h]
  exact (S.isCompact'.isClosed.union (L₀.isClosed_carrier.prod isClosed_Iic)).union
    (L₁.isClosed_carrier.prod isClosed_Ici)

/-- A chart of the cobordism, made smaller, is one of the union. -/
theorem exists_chart_beside_left (h : S.AvoidsLink K) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ S.carrier) :
    ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
      IsPositiveChart (S.carrier ∪ {p | p.1 ∈ K.carrier}) (besideCoframe S K) V φ ∧
      p ∈ φ '' V := by
  obtain ⟨V, φ, hφ, hpV⟩ := S.exists_chart' p hp
  refine ⟨V, φ, hφ, hφ.of_inter_eq (isClosed_preimage_carrier (K := K)).isOpen_compl ?_
    (fun q hq => h _ (hφ.mapsTo hq)) (fun q hq => besideCoframe_of_notMem (h _ (hφ.mapsTo hq))),
    hpV⟩
  ext q
  exact ⟨fun hq => ⟨.inl hq.1, hq.2⟩, fun hq => ⟨hq.1.resolve_right hq.2, hq.2⟩⟩

/-- A chart of the cylinder, made smaller, is one of the union. -/
theorem exists_chart_beside_right (h : S.AvoidsLink K) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p.1 ∈ K.carrier) :
    ∃ V φ, IsPositiveChart {p | p.1 ∈ K.carrier} (cylinder K).coframe V φ ∧
      IsPositiveChart (S.carrier ∪ {p | p.1 ∈ K.carrier}) (besideCoframe S K) V φ ∧
      p ∈ φ '' V := by
  obtain ⟨V, φ, hφ, hpV⟩ := (cylinder K).exists_chart' p hp
  refine ⟨V, φ, hφ, hφ.of_inter_eq S.isClosed_carrier'.isOpen_compl ?_
    (fun q hq hc => h _ hc (hφ.mapsTo hq)) (fun q hq => besideCoframe_of_mem (hφ.mapsTo hq)),
    hpV⟩
  ext q
  exact ⟨fun hq => ⟨.inr hq.1, hq.2⟩, fun hq => ⟨hq.1.resolve_left hq.2, hq.2⟩⟩

/-- A cobordism with a cylinder beside it. -/
@[simps carrier coframe]
def beside (S : LinkCobordism L₀ L₁)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (h : S.AvoidsLink K) :
    LinkCobordism (L₀.append K h.disjoint_left) (L₁.append K h.disjoint_right) where
  carrier := S.carrier ∪ {p | p.1 ∈ K.carrier}
  coframe := besideCoframe S K
  exists_chart' := by
    rintro p (hp | hp)
    · obtain ⟨V, φ, -, hφ, hpV⟩ := exists_chart_beside_left h hp
      exact ⟨V, φ, hφ, hpV⟩
    · obtain ⟨V, φ, -, hφ, hpV⟩ := exists_chart_beside_right h hp
      exact ⟨V, φ, hφ, hpV⟩
  isCompact' := by
    rw [Set.union_inter_distrib_right]
    exact S.isCompact'.union (cylinder K).isCompact'
  bottom' := by
    obtain ⟨ε, hε, hb⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun k s => ?_⟩⟩
    · rw [Link.carrier_append]
      exact or_congr ((hb t ht).1 x) Iff.rfl
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [show (⇑(L₀.append K h.disjoint_left) (Fin.castAdd m i)) = L₀ i from
          funext fun s => Link.append_castAdd _ _ _ i s]
        rw [besideCoframe_of_notMem (h _ (((hb t ht).1 _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)))]
        exact (hb t ht).2 i s
      · rw [show (⇑(L₀.append K h.disjoint_left) (Fin.natAdd n₀ j)) = K j from
          funext fun s => Link.append_natAdd _ _ _ j s]
        rw [besideCoframe_of_mem (Set.mem_iUnion.2 ⟨j, s, rfl⟩), K.velocityAt_apply]
  top' := by
    obtain ⟨ε, hε, hb⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun k s => ?_⟩⟩
    · rw [Link.carrier_append]
      exact or_congr ((hb t ht).1 x) Iff.rfl
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [show (⇑(L₁.append K h.disjoint_right) (Fin.castAdd m i)) = L₁ i from
          funext fun s => Link.append_castAdd _ _ _ i s]
        rw [besideCoframe_of_notMem (h _ (((hb t ht).1 _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)))]
        exact (hb t ht).2 i s
      · rw [show (⇑(L₁.append K h.disjoint_right) (Fin.natAdd n₁ j)) = K j from
          funext fun s => Link.append_natAdd _ _ _ j s]
        rw [besideCoframe_of_mem (Set.mem_iUnion.2 ⟨j, s, rfl⟩), K.velocityAt_apply]

/-- One isotopy of cobordisms followed by another. -/
theorem IsotopicB.followedBy {S T U : LinkCobordism L₀ L₁} :
    S.IsotopicB T → T.IsotopicB U → S.IsotopicB U
  | ⟨f, hf, f_zero, f_fix, f_carrier, f_chart⟩, ⟨g, hg, g_zero, g_fix, g_carrier, g_chart⟩ =>
    ⟨fun t => (f t).trans (g t), hg.comp (contDiff_fst.prodMk hf),
      fun x => (congrArg (g 0) (f_zero x)).trans (g_zero x),
      fun t x hx => (congrArg (g t) (f_fix t x hx)).trans (g_fix t x hx),
      (Set.image_comp (g 1) (f 1) S.carrier).trans ((congrArg (g 1 '' ·) f_carrier).trans
        g_carrier),
      fun V φ hφ => g_chart V _ (f_chart V φ hφ)⟩

/-- Two cobordisms with one carrier and a common positive chart at every point are isotopic. -/
theorem IsotopicB.of_forall_exists_chart {S T : LinkCobordism L₀ L₁} (hc : S.carrier = T.carrier)
    (h : ∀ p ∈ S.carrier, ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
      IsPositiveChart T.carrier T.coframe V φ ∧ p ∈ φ '' V) : S.IsotopicB T := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    (Set.image_id _).trans hc, fun V φ hφ => ?_⟩
  show IsPositiveChart T.carrier T.coframe V φ
  refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, hc ▸ hφ.2.2.2.1, fun q hq => ?_⟩
  obtain ⟨W, ξ, hξS, hξT, r, hr, hrq⟩ := h _ (hφ.mapsTo hq)
  obtain ⟨a, b, c, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξS hq hr hrq.symm
  have hpos := hξT.wedge_pos hr
  rw [← hrq, h1, h2]
  simp only [wedge, map_add, map_smul, smul_eq_mul] at hpos ⊢
  nlinarith [mul_pos hdet hpos]

theorem AvoidsLink.stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (h : S.AvoidsLink K) (h' : S'.AvoidsLink K) : (S.stack S').AvoidsLink K := by
  rintro p (⟨-, hp⟩ | ⟨-, hp⟩)
  · exact h (p.1, 2 * p.2) hp
  · exact h' (p.1, 2 * p.2 - 1) hp

/-- A stack of unions with one cylinder is the union of the stack with it. -/
theorem beside_stack_isotopicB {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (h : S.AvoidsLink K) (h' : S'.AvoidsLink K) :
    ((S.stack S').beside K (h.stack h')).IsotopicB
      ((S.beside K h).stack (S'.beside K h')) := by
  set A := (S.stack S').beside K (h.stack h')
  set B := (S.beside K h).stack (S'.beside K h')
  have hcar : A.carrier = B.carrier := by
    ext p
    constructor
    · rintro ((⟨ht, hp⟩ | ⟨ht, hp⟩) | hp)
      · exact .inl ⟨ht, .inl hp⟩
      · exact .inr ⟨ht, .inl hp⟩
      · exact (le_total p.2 (1 / 2)).imp (fun ht => ⟨ht, .inr hp⟩) fun ht => ⟨ht, .inr hp⟩
    · rintro (⟨ht, hp | hp⟩ | ⟨ht, hp | hp⟩)
      · exact .inl (.inl ⟨ht, hp⟩)
      · exact .inr hp
      · exact .inl (.inr ⟨ht, hp⟩)
      · exact .inr hp
  refine IsotopicB.of_forall_exists_chart hcar ?_
  rintro p (hp | hp)
  · obtain ⟨V, φ, hφ, hφA, hpV⟩ := exists_chart_beside_left (h.stack h') hp
    refine ⟨V, φ, hφA, ⟨hφA.1, hφA.2.1, hφA.2.2.1, hcar ▸ hφA.2.2.2.1, fun q hq => ?_⟩, hpV⟩
    have hn : (φ q).1 ∉ K.carrier := h.stack h' _ (hφ.mapsTo hq)
    show 0 < wedge (if (φ q).2 ≤ 1 / 2 then rescaleCoframe 2 (besideCoframe S K _)
      else rescaleCoframe 2 (besideCoframe S' K _)) _ _
    simp only [besideCoframe, if_neg hn]
    exact hφ.wedge_pos hq
  · obtain ⟨V, φ, hφ, hφA, hpV⟩ := exists_chart_beside_right (h.stack h') hp
    refine ⟨V, φ, hφA, ⟨hφA.1, hφA.2.1, hφA.2.2.1, hcar ▸ hφA.2.2.2.1, fun q hq => ?_⟩, hpV⟩
    have hm : (φ q).1 ∈ K.carrier := hφ.mapsTo hq
    show 0 < wedge (if (φ q).2 ≤ 1 / 2 then rescaleCoframe 2 (besideCoframe S K _)
      else rescaleCoframe 2 (besideCoframe S' K _)) _ _
    simp only [besideCoframe, if_pos hm, ite_self]
    have hw := hφ.wedge_pos hq
    simp only [cylinder, wedge, rescaleCoframe, collarCoframe] at hw ⊢
    simpa using hw

end LinkCobordism

end Knot

end
