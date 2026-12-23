/-
Systems of pairs with surgery: the second map determines the first.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.SolidTori

/-!
# The second map determines the first

In a system of pairs with surgery all connected bordisms between two surfaces have the same pairs,
up to linear combinations, and a bordism that is not connected has no more: a neck without strands
may be cut.  So every cylinder may be cut along a sphere, and what is known of fillings of the
sphere by a ball holds for all fillings.  A bent cylinder over the sphere then has the pairs of two
balls, so that every cylinder may be cut along the empty surface.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.total`: the span of all pairs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.hull_eq_of_isConnected`
* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.collar_mem_span`
* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.eq_zero`
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u u₁

namespace FurtherTheorems.GeneralisedOrbifolds.PairSystem

variable {k : Type v} [Field k] {B : Type u} [Category.{w} B] [MonoidalCategory B]
  {𝒮 : PairSystem.{w, v, u, u₁} k B} {M N P : B}

/-- The pairs of a composite are in a submodule that contains the composites of pairs. -/
theorem hull_comp_le {f : M ⟶ N} {g : N ⟶ P} {a : 𝒮.Ob M} {c : 𝒮.Ob P} (τ : 𝒮.Tri N)
    {K : Submodule k ((𝒮.fst a ⟶ 𝒮.fst c) × (𝒮.snd a ⟶ 𝒮.snd c))}
    (hK : ∀ b, 𝒮.tri b = τ → ∀ p ∈ 𝒮.pairs f a b, ∀ q ∈ 𝒮.pairs g b c,
      (p.1 ≫ q.1, p.2 ≫ q.2) ∈ K) : 𝒮.hull (f ≫ g) a c ≤ K := by
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨b, hb, p, hp, q, hq, rfl⟩ := 𝒮.exists_cut τ x hx
  exact hK b hb p hp q hq

variable (𝒮) in
/-- The span of the pairs of all morphisms. -/
def total (a : 𝒮.Ob M) (b : 𝒮.Ob N) :
    Submodule k ((𝒮.fst a ⟶ 𝒮.fst b) × (𝒮.snd a ⟶ 𝒮.snd b)) :=
  ⨆ f : M ⟶ N, 𝒮.hull f a b

theorem hull_le_total (f : M ⟶ N) (a : 𝒮.Ob M) (b : 𝒮.Ob N) : 𝒮.hull f a b ≤ 𝒮.total a b :=
  le_iSup (fun f : M ⟶ N => 𝒮.hull f a b) f

theorem mem_total {f : M ⟶ N} {a : 𝒮.Ob M} {b : 𝒮.Ob N}
    {p : (𝒮.fst a ⟶ 𝒮.fst b) × (𝒮.snd a ⟶ 𝒮.snd b)} (hp : p ∈ 𝒮.pairs f a b) : p ∈ 𝒮.total a b :=
  hull_le_total _ _ _ (Submodule.subset_span hp)

theorem collar_comp_total {a : 𝒮.Ob M} {b : 𝒮.Ob N}
    {x : (𝒮.fst a ⟶ 𝒮.fst b) × (𝒮.snd a ⟶ 𝒮.snd b)} (hx : x ∈ 𝒮.total a b) :
    𝒮.collar a ≫ x.1 = x.1 := by
  induction hx using Submodule.iSup_induction' with
  | mem f x hx => exact collar_comp_hull hx
  | zero => simp
  | add x x' _ _ h h' => simp [Preadditive.comp_add, h, h']

/-- Composites of maps in the spans of all pairs. -/
theorem total_comp {a : 𝒮.Ob M} {b : 𝒮.Ob N} {c : 𝒮.Ob P}
    {x : (𝒮.fst a ⟶ 𝒮.fst b) × (𝒮.snd a ⟶ 𝒮.snd b)} (hx : x ∈ 𝒮.total a b)
    {y : (𝒮.fst b ⟶ 𝒮.fst c) × (𝒮.snd b ⟶ 𝒮.snd c)} (hy : y ∈ 𝒮.total b c) :
    (x.1 ≫ y.1, x.2 ≫ y.2) ∈ 𝒮.total a c := by
  simp only [total, hull, ← Submodule.span_iUnion] at hx hy ⊢
  refine comp_mem_span (fun p hp q hq => ?_) hx hy
  obtain ⟨f, hf⟩ := Set.mem_iUnion.1 hp
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hq
  exact Set.mem_iUnion.2 ⟨f ≫ g, 𝒮.comp_mem p hf q hg⟩

namespace SurgeryData

variable (𝒟 : 𝒮.SurgeryData)

/-- Two balls have no more pairs than the cylinder over the sphere. -/
theorem hull_cap_ball_le (c c' : 𝒮.Ob 𝒟.S) (hc : 𝒮.tri c = 𝒮.tri 𝒟.sphere)
    (hc' : 𝒮.tri c' = 𝒮.tri 𝒟.sphere) :
    𝒮.hull (𝒟.cap ≫ 𝒟.ball) c c' ≤ 𝒮.hull (𝟙 𝒟.S) c c' := by
  obtain ⟨p, hp, q, hq, -, h₁, h₂⟩ := 𝒟.exists_neck
  refine hull_comp_le (𝒮.tri 𝒟.o) fun b _ r hr s hs => ?_
  obtain rfl := 𝒟.eq_o b
  obtain ⟨m, hm⟩ := 𝒟.span 𝒟.connected_id_sphere c 𝒟.sphere (r.2 ≫ p.2)
  obtain ⟨n, hn⟩ := 𝒟.span 𝒟.connected_id_sphere 𝒟.sphere c' (q.2 ≫ s.2)
  have hr' : m ≫ q.1 = r.1 := (𝒟.faithful_cap c hc).eq (z := r.2) (by
    simpa [h₁] using hull_comp hm hq) (Submodule.subset_span hr)
  have hs' : p.1 ≫ n = s.1 := (𝒟.faithful_ball c' hc').eq (z := s.2) (by
    simpa [reassoc_of% h₁] using hull_comp hp hn) (Submodule.subset_span hs)
  have h := hull_comp hm (hull_comp h₂ hn)
  rw [Category.comp_id, Category.comp_id] at h
  convert h using 2
  · simp [← hr', ← hs']
  · simp [reassoc_of% h₁]

/-- All connected bordisms have the same pairs, up to linear combinations. -/
theorem hull_eq_of_isConnected {f f' : M ⟶ N} (hf : 𝒟.IsConnected f) (hf' : 𝒟.IsConnected f')
    (a : 𝒮.Ob M) (b : 𝒮.Ob N) : 𝒮.hull f a b = 𝒮.hull f' a b := by
  refine 𝒟.surgery hf hf' (fun g => 𝒮.hull f a b = 𝒮.hull g a b) (fun E h => h.trans ?_) rfl
  have H : ∀ (c : 𝒮.Ob 𝒟.T) (c' : 𝒮.Ob (𝟙_ B)), 𝒮.hull 𝒟.solid c c' = 𝒮.hull 𝒟.turned c c' :=
    fun c c' => by
      obtain rfl := 𝒟.eq_o c'
      exact 𝒟.hull_solid_eq c
  exact le_antisymm (hull_replace_le (𝒮.tri 𝒟.torus) (𝒮.tri 𝒟.o) (fun c c' _ _ => (H c c').le) _ _)
    (hull_replace_le (𝒮.tri 𝒟.torus) (𝒮.tri 𝒟.o) (fun c c' _ _ => (H c c').ge) _ _)

/-- Every bordism has no more pairs than some connected one. -/
theorem exists_isConnected_hull_le (h : 𝒟.IsInhabited M ∨ 𝒟.IsInhabited N) (f : M ⟶ N) :
    ∃ g : M ⟶ N, 𝒟.IsConnected g ∧ ∀ (a : 𝒮.Ob M) (b : 𝒮.Ob N), 𝒮.hull f a b ≤ 𝒮.hull g a b := by
  refine 𝒟.tube h (fun f => ∃ g : M ⟶ N, 𝒟.IsConnected g ∧
    ∀ (a : 𝒮.Ob M) (b : 𝒮.Ob N), 𝒮.hull f a b ≤ 𝒮.hull g a b)
    (fun f hf => ⟨f, hf, fun _ _ => le_rfl⟩) (fun E => ?_) f
  rintro ⟨g, hg, hle⟩
  refine ⟨g, hg, fun a b => le_trans ?_ (hle a b)⟩
  have h := hull_replace_le (a := a) (b := b) (𝒮.tri 𝒟.sphere) (𝒮.tri 𝒟.sphere)
    𝒟.hull_cap_ball_le
    ((λ_ M).inv ≫ 𝒟.pairing.coevaluation' ▷ M ≫ (α_ 𝒟.S 𝒟.S' M).hom) ((α_ 𝒟.S 𝒟.S' M).inv ≫ E)
  convert h using 2
  · simp
  · simp

/-- All pairs are pairs of any connected bordism. -/
theorem total_le_hull (h : 𝒟.IsInhabited M ∨ 𝒟.IsInhabited N) {f : M ⟶ N} (hf : 𝒟.IsConnected f)
    (a : 𝒮.Ob M) (b : 𝒮.Ob N) : 𝒮.total a b ≤ 𝒮.hull f a b := by
  refine iSup_le fun g => ?_
  obtain ⟨g', hg', hle⟩ := 𝒟.exists_isConnected_hull_le h g
  exact (hle a b).trans (𝒟.hull_eq_of_isConnected hg' hf a b).le

/-- Bordisms from the sphere to the empty surface: the second map determines the first. -/
theorem eq_zero_of_sphere (a : 𝒮.Ob 𝒟.S) {y} (hy : (y, 0) ∈ 𝒮.total a 𝒟.o) : y = 0 :=
  IsFaithfulOn.of_source _ 𝒟.faithful_cap a y
    (𝒟.total_le_hull (.inl 𝒟.inhabited_sphere) 𝒟.connected_cap _ _ hy)

/-- The collar of every surface goes through the sphere. -/
theorem collar_mem_of_comp (a : 𝒮.Ob M)
    {K : Submodule k ((𝒮.fst a ⟶ 𝒮.fst a) × (𝒮.snd a ⟶ 𝒮.snd a))}
    (hK : ∀ b : 𝒮.Ob 𝒟.S, ∀ p ∈ 𝒮.total a b, ∀ q ∈ 𝒮.total b a, (p.1 ≫ q.1, p.2 ≫ q.2) ∈ K) :
    (𝒮.collar a, 𝟙 (𝒮.snd a)) ∈ K := by
  have hmem := 𝒮.collar_mem a
  rcases 𝒟.inhabited_or_iso M with hM | ⟨⟨i⟩⟩
  · obtain ⟨f, g, hfg⟩ := 𝒟.exists_through_sphere hM
    refine hull_comp_le (𝒮.tri 𝒟.sphere) (fun b _ p hp q hq => hK b p ?_ q ?_)
      (𝒟.total_le_hull (.inl hM) hfg a a (hull_le_total _ _ _ hmem))
    · exact mem_total hp
    · exact mem_total hq
  · rw [← i.hom_inv_id] at hmem
    refine hull_comp_le (𝒮.tri 𝒟.o) (fun b _ s hs t ht => ?_) hmem
    obtain rfl := 𝒟.eq_o b
    obtain ⟨p, hp, q, hq, h₁, h₂, -⟩ := 𝒟.exists_neck
    have := hK _ _ (total_comp (mem_total hs) (hull_le_total _ _ _ hp)) _
      (total_comp (hull_le_total _ _ _ hq) (mem_total ht))
    simpa [reassoc_of% h₁, reassoc_of% h₂] using this

/-- **The second map determines the first** in the bordisms to the empty surface. -/
theorem eq_zero (a : 𝒮.Ob M) {y} (hy : (y, 0) ∈ 𝒮.total a 𝒟.o) : y = 0 := by
  have h : (𝒮.collar a, 𝟙 (𝒮.snd a)) ∈ LinearMap.ker
      ((Linear.rightComp k (𝒮.fst a) y).comp (LinearMap.fst k _ (𝒮.snd a ⟶ 𝒮.snd a))) :=
    𝒟.collar_mem_of_comp a fun b p hp q hq => by
      have := 𝒟.eq_zero_of_sphere b (by simpa using total_comp hq hy)
      simp [this]
  exact (collar_comp_total hy).symm.trans (by simpa using h)

/-- The cylinder over the sphere may be cut along the empty surface. -/
theorem collar_mem_span_of_sphere (τ : 𝒮.Tri (𝒟.S ⊗ 𝒟.S')) (a : 𝒮.Ob 𝒟.S) :
    (𝒮.collar a, 𝟙 (𝒮.snd a)) ∈ Submodule.span k
      {x | ∃ p ∈ 𝒮.total a 𝒟.o, ∃ q ∈ 𝒮.total 𝒟.o a, x = (p.1 ≫ q.1, p.2 ≫ q.2)} := by
  have hmem := 𝒮.collar_mem a
  have e : 𝟙 𝒟.S = ((ρ_ 𝒟.S).inv ≫ 𝒟.S ◁ 𝒟.pairing'.coevaluation' ≫ (α_ 𝒟.S 𝒟.S' 𝒟.S).inv) ≫
      𝒟.pairing'.evaluation' ▷ 𝒟.S ≫ (λ_ 𝒟.S).hom := by
    have := 𝒟.pairing'.coevaluation_evaluation'
    simp [reassoc_of% this]
  rw [e] at hmem
  refine (Submodule.span_le.2 fun x hx => ?_ : 𝒮.hull _ a a ≤ _) hmem
  obtain ⟨c, c', -, -, l, l', ⟨⟨q, z⟩, hq, hp⟩, hl⟩ :=
    𝒮.exists_replace _ _ _ τ (𝒮.tri 𝒟.o) x hx
  obtain rfl := 𝒟.eq_o c'
  obtain ⟨y, hy⟩ := 𝒟.span_caps c z
  have hyq : q = y := sub_eq_zero.1 (𝒟.eq_zero c
    (by simpa using Submodule.sub_mem _ (mem_total hq) (hull_le_total _ _ _ hy)))
  have h := (Submodule.span_le.2 fun q hq => Submodule.subset_span (hl _ q hq) :
    𝒮.hull _ c 𝒟.o ≤ (𝒮.hull _ a a).comap (l.prodMap l')) hy
  rw [Submodule.mem_comap, LinearMap.prodMap_apply, ← hyq, ← hp] at h
  refine hull_comp_le (f := 𝒟.cap) (g := 𝒟.ball) (𝒮.tri 𝒟.o) (fun b _ p hp q hq => ?_) ?_
  · obtain rfl := 𝒟.eq_o b
    exact Submodule.subset_span ⟨p, mem_total hp, q, mem_total hq, rfl⟩
  · convert h using 2
    have := 𝒟.pairing'.coevaluation_evaluation'
    rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
      ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, reassoc_of% this]
    simp

/-- **Every cylinder may be cut along the empty surface.** -/
theorem collar_mem_span (τ : 𝒮.Tri (𝒟.S ⊗ 𝒟.S')) (a : 𝒮.Ob M) :
    (𝒮.collar a, 𝟙 (𝒮.snd a)) ∈ Submodule.span k
      {x | ∃ p ∈ 𝒮.total a 𝒟.o, ∃ q ∈ 𝒮.total 𝒟.o a, x = (p.1 ≫ q.1, p.2 ≫ q.2)} := by
  refine 𝒟.collar_mem_of_comp a fun b p hp q hq => ?_
  let φ := ((Linear.leftComp k _ p.1).comp (Linear.rightComp k _ q.1)).prodMap
    ((Linear.leftComp k _ p.2).comp (Linear.rightComp k _ q.2))
  have h := Submodule.mem_map_of_mem (f := φ) (𝒟.collar_mem_span_of_sphere τ b)
  rw [show φ (𝒮.collar b, 𝟙 (𝒮.snd b)) = (p.1 ≫ q.1, p.2 ≫ q.2) by
    simp [φ, collar_comp_total hq], Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩
  exact ⟨_, total_comp hp hr, _, total_comp hs hq, by simp [φ]⟩

end SurgeryData

end FurtherTheorems.GeneralisedOrbifolds.PairSystem

end
