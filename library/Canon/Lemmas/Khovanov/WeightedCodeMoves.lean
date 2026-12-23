/-
The annular homology of weighted Gauss codes under kinks and bigons.
-/
import Canon.Lemmas.Khovanov.WeightedCodeErase
import Canon.Lemmas.Khovanov.MoveCubes

/-!
# Weighted codes under the first two Reidemeister moves

Removing a kink whose loop has weight zero keeps the annular homology of bounded codes.  Removing
a bigon whose sides have weight zero from a bounded code leaves a bounded code with the
same annular homology, gradings and operators.

## Main results

* `Reidemeister.WeightedCode.homologyEquiv_kink`, `Reidemeister.WeightedCode.move_bigon`.
-/

namespace Diagram.PD

variable {D : PD}

/-- At a crossing smoothed so that the dart `(c, i)` is not joined to the next one, the exchange
of these two darts puts opposite darts on one circle. -/
theorem dartCircle_swap_opp {s : D.State} {c : D.Crossing} {i : ZMod 4}
    (hs : s c = !D.isOver (c, i)) (k : ZMod 4) :
    D.dartCircle s (c, Equiv.swap i (i + 1) (k + 2)) =
      D.dartCircle s (c, Equiv.swap i (i + 1) k) := by
  have key : ∀ (i k : ZMod 4) (o : Bool), Equiv.swap i (i + 1) (k + 2) =
      if (decide (Equiv.swap i (i + 1) k = 1 ∨ Equiv.swap i (i + 1) k = 3) == o) =
        !(decide (i = 1 ∨ i = 3) == o) then Equiv.swap i (i + 1) k + 1
      else Equiv.swap i (i + 1) k - 1 := by decide
  have e : D.smooth s (c, Equiv.swap i (i + 1) k) = (c, Equiv.swap i (i + 1) (k + 2)) := by
    rw [key i k (D.oddOver c), ← D.isOver_eq, ← D.isOver_eq, ← hs]
    unfold smooth
    split_ifs <;> rfl
  rw [← e]
  exact D.dartCircle_smooth s _

/-- The exchange of the two ends of an arc commutes with the arcs. -/
theorem edge_swap_edge (d u : D.Dart) :
    D.edge (Equiv.swap d (D.edge d) u) = Equiv.swap d (D.edge d) (D.edge u) := by
  have h := (Function.Involutive.injective D.edge_edge).swap_apply d (D.edge d) u
  rw [D.edge_edge, Equiv.swap_comm] at h
  exact h.symm

/-- The exchange of the two sides of a bigon commutes with the arcs. -/
theorem edge_swap_bigon {a b : D.Dart} (hne : a.1 ≠ b.1) (hab : D.edge (D.rot a) = b)
    (hba : D.edge (D.rot b) = a) (u : D.Dart) :
    D.edge ((Equiv.swap a (D.rot a) * Equiv.swap b (D.rot b)) u) =
      (Equiv.swap a (D.rot a) * Equiv.swap b (D.rot b)) (D.edge u) := by
  have hfix : ∀ v : D.Dart, v.1 = b.1 → Equiv.swap a (D.rot a) v = v := fun v hv =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hne (by rw [← h, hv]))
      (fun h => hne (by rw [← hv, h]; rfl))
  have hcomm : Equiv.swap a (D.rot a) * Equiv.swap b (D.rot b) =
      Equiv.swap b (D.rot b) * Equiv.swap a (D.rot a) := by
    rw [Equiv.mul_swap_eq_swap_mul, hfix b rfl, hfix (D.rot b) rfl]
  have ea : D.edge a = D.rot b := by rw [← hba, D.edge_edge]
  have eb : D.edge b = D.rot a := by rw [← hab, D.edge_edge]
  have inj := Function.Involutive.injective D.edge_edge
  conv_rhs => rw [hcomm]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← inj.swap_apply, hab, ea, ← inj.swap_apply,
    hba, eb, Equiv.swap_comm (D.rot b), Equiv.swap_comm (D.rot a)]

end Diagram.PD

namespace Reidemeister

open KhovanovB KhovanovB.CircleWeight KhovanovB.WeightedCube Diagram Diagram.PD Function

namespace GaussCode

variable {n n₀ : ℕ} {G : GaussCode (Fin n)} [G.Planar]

/-- The weight of an arc whose start is a passage of weight zero. -/
theorem edgeWeight_eq_zero {ω : Fin n × Bool → ℤ} {w : G.toPD.Edge → ℤ}
    (hw : ∀ q, w (G.toPD.edgeOf (G.outDart q)) = ω q) {d : G.toPD.Dart}
    (h : ∀ r, G.outDart r = d ∨ G.outDart r = G.edge d → ω r = 0) :
    w (G.toPD.edgeOf d) = 0 := by
  cases hd : G.dartOut d
  · have e : G.toPD.edgeOf (G.edge d) = G.toPD.edgeOf d :=
      (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := G.toPD) _ _).2 (Or.inr (G.edge_edge d).symm)
    have hd' : G.dartOut (G.edge d) = true := by rw [dartOut_edge, hd]; rfl
    rw [← e, ← G.outDart_dartPassage _ hd', hw]
    exact h _ (Or.inr (G.outDart_dartPassage _ hd'))
  · rw [← G.outDart_dartPassage d hd, hw]
    exact h _ (Or.inl (G.outDart_dartPassage d hd))

variable {s : G.toPD.State} {π : Equiv.Perm G.toPD.Dart}

/-- A permutation of darts that is an involution and commutes with the arcs sends the starts of
the arcs to every circle. -/
theorem exists_outDart_circle (hπ : ∀ u, π (π u) = u)
    (he : ∀ u, G.toPD.edge (π u) = π (G.toPD.edge u)) (d : G.toPD.Dart) :
    ∃ r, G.toPD.dartCircle s (π (G.outDart r)) = G.toPD.dartCircle s d := by
  rcases G.exists_inDart_or_outDart (π d) with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨G.nxt.symm q, ?_⟩
    have e : d = π (G.inDart q) := by rw [← hq, hπ]
    rw [e, ← G.edge_outDart_of_nxt (G.nxt.apply_symm_apply q)]
    exact (((congrArg _ (he _)).symm).trans (G.toPD.dartCircle_edge s _)).symm
  · exact ⟨q, by rw [← hq, hπ]⟩

/-- If opposite darts at a passage go to one circle, the starts of the arcs into it and out of it
go to one circle. -/
theorem dartCircle_nxt (he : ∀ u, G.toPD.edge (π u) = π (G.toPD.edge u)) (r : Fin n × Bool)
    (hopp : ∀ u : G.toPD.Dart, u.1 = (G.nxt r).1 →
      G.toPD.dartCircle s (π (G.toPD.opp u)) = G.toPD.dartCircle s (π u)) :
    G.toPD.dartCircle s (π (G.outDart (G.nxt r))) = G.toPD.dartCircle s (π (G.outDart r)) := by
  rw [← G.opp_inDart, hopp _ rfl, ← G.edge_outDart_of_nxt (rfl : G.nxt r = G.nxt r)]
  exact ((congrArg _ (he _)).symm).trans (G.toPD.dartCircle_edge s _)

/-- The passages at which the two sides of a bigon start have weight zero. -/
theorem bigon_sides_zero {x y : Fin n} {par : Bool} {a b : Fin n × ZMod 4}
    (hab : (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) (h1 : G.edge (a.1, a.2 + 1) = b)
    (h2 : G.edge (b.1, b.2 + 1) = a) (hoa : slotUpper a.2 = true) (hob : slotUpper b.2 = false)
    (hpar : par = true ↔ G.dartOut a ≠ G.dartOut b)
    (hax : (if G.dartOut a then a.1 else b.1) = x) (hxy : x ≠ y) {ω : Fin n × Bool → ℤ}
    (hzu : ω (x, true) = 0) (hzl : ω (if par then x else y, false) = 0) {r : Fin n × Bool}
    (hr : (G.outDart r = a ∨ G.outDart r = G.toPD.rot a) ∨
      (G.outDart r = b ∨ G.outDart r = G.toPD.rot b)) : ω r = 0 := by
  have hrot : ∀ d : Fin n × ZMod 4, slotUpper (G.toPD.rot d).2 =
      !slotUpper d.2 := fun d => by
    have : ∀ i : ZMod 4, slotUpper (i + 1) = !slotUpper i := by decide
    exact this d.2
  have hea : G.dartOut (G.toPD.rot a) = !G.dartOut b := by
    rw [← h1, dartOut_edge, Bool.not_not]
    rfl
  have heb : G.dartOut (G.toPD.rot b) = !G.dartOut a := by
    rw [← h2, dartOut_edge, Bool.not_not]
    rfl
  have h3 := G.dartOut_outDart r
  have h4 := G.dartPassage_outDart r
  rw [← h4]
  rcases hr with (hr | hr) | (hr | hr) <;> rw [hr] at h3 ⊢
  · rw [if_pos h3] at hax
    show ω (a.1, slotUpper a.2) = 0
    rw [hoa, hax, hzu]
  · rw [hea] at h3
    show ω (a.1, slotUpper (G.toPD.rot a).2) = 0
    rw [hrot, hoa]
    cases hp : par <;> rw [hp] at hzl hpar <;> cases ha : G.dartOut a <;> rw [ha] at hax hpar
    · rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd ((show b.1 = x from hax).symm.trans e2) hxy
      · rw [e1]
        exact hzl
    all_goals simp_all
  · show ω (b.1, slotUpper b.2) = 0
    rw [hob]
    cases hp : par <;> rw [hp] at hzl hpar <;> cases ha : G.dartOut a <;> rw [ha] at hax hpar
    · simp_all
    · rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e2]
        exact hzl
      · exact absurd ((show a.1 = x from hax).symm.trans e1) hxy
    · rw [show b.1 = x from hax]
      exact hzl
    · simp_all
  · rw [heb] at h3
    show ω (b.1, slotUpper (G.toPD.rot b).2) = 0
    rw [hrot, hob]
    have ha : G.dartOut a = false := by simpa using h3
    rw [if_neg (by rw [ha]; exact Bool.false_ne_true)] at hax
    rw [hax]
    exact hzu

omit [G.Planar] in
/-- Removing two crossings keeps the sums over classes in which every passage at them lies with
its predecessor. -/
theorem sum_killWeight_pair {x y : Fin n} (hxy : x ≠ y) (ω : Fin n × Bool → ℤ)
    {γ : Type*} [DecidableEq γ] (κ : Fin n × Bool → γ)
    (hκ : ∀ r, (G.nxt r).1 = x ∨ (G.nxt r).1 = y → κ (G.nxt r) = κ r) (c : γ)
    (hdisj : Disjoint (G.closedPassages y) ((G.kill y).closedPassages x)) :
    (∑ r, if κ r = c then ω r else 0) =
      (∑ r, if κ r = c then (G.kill y).killWeight (G.killWeight ω y) x r else 0) +
        ∑ j ∈ (G.closedPassages y).disjUnion ((G.kill y).closedPassages x) hdisj,
          if κ j = c then (if j.1 = y then G.closedWeight ω y j
            else (G.kill y).closedWeight (G.killWeight ω y) x j) else 0 := by
  rw [G.sum_killWeight y ω κ (fun r hr => hκ r (Or.inr hr)) c,
    (G.kill y).sum_killWeight x (G.killWeight ω y) κ (fun r hr =>
      skipPoint_inv (P := fun r : Fin n × Bool => r.1 = x ∨ r.1 = y) (q := (y, true))
        (Or.inr rfl) (fun r' hr' => skipPoint_inv (q := (y, false))
          (P := fun r : Fin n × Bool => r.1 = x ∨ r.1 = y) (Or.inr rfl) hκ r' hr')
        r (Or.inl hr)) c,
    Finset.sum_disjUnion, add_assoc, add_comm (∑ j ∈ (G.kill y).closedPassages x, _)]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_)
    (Finset.sum_congr rfl fun j hj => ?_))
  · rw [if_pos (fst_of_mem_closedPassages hj)]
  · rw [if_neg (fun e => hxy ((fst_of_mem_closedPassages hj).symm.trans e))]

omit [G.Planar] in
/-- Counting signs across the removal of crossings. -/
theorem card_filter_sgn {G₀ : GaussCode (Fin n₀)} {f : Fin n₀ → Fin n} (hf : Injective f)
    (hsgn : ∀ c, G.sgn (f c) = G₀.sgn c) {S : Finset (Fin n)}
    (hS : ∀ b, b ∈ S ↔ ∀ c, f c ≠ b) (v : Bool) :
    (Finset.univ.filter fun c => G.sgn c = v).card =
      (Finset.univ.filter fun c => G₀.sgn c = v).card + (S.filter fun c => G.sgn c = v).card := by
  classical
  rw [← Finset.card_map ⟨f, hf⟩, ← Finset.card_union_of_disjoint]
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Embedding.coeFn_mk]
    constructor
    · intro hb
      by_cases hS' : b ∈ S
      · exact Or.inr ⟨hS', hb⟩
      · rw [hS] at hS'
        push Not at hS'
        obtain ⟨c, rfl⟩ := hS'
        exact Or.inl ⟨c, by rw [← hsgn, hb], rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨-, hb⟩)
      · rw [hsgn, hc]
      · exact hb
  · rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hb
    exact (hS _).1 (Finset.mem_filter.1 hb').1 c rfl

end GaussCode

namespace WeightedCode

variable {R : Type*} [CommRing R]

/-- Weights that give circles the same weights up to a renumbering of the components without
crossings have equivalent homologies. -/
theorem planarEquiv_of_perm {D : PD} {u w : D.Edge → ℤ}
    (hw : ∀ s C, |circleWeight (D.circleOf s) w C| ≤ 1) (σ : Equiv.Perm (Fin D.loops))
    (h : ∀ t z, circleWeight (D.circleOf t) u (D.circleOf t z) =
      circleWeight (D.circleOf t) w (D.circleOf t (Sum.map id σ z))) (a b : ℤ) :
    PlanarEquiv R D u a b D w a b := by
  have hu : ∀ s C, |circleWeight (D.circleOf s) u C| ≤ 1 := by
    intro s C
    obtain ⟨z, rfl⟩ := D.circleOf_surjective s C
    rw [h]
    exact hw _ _
  have hinv : ∀ z : D.Edge, Sum.map id σ (Sum.map id σ.symm z) = z := by
    rintro (q | l)
    · rfl
    · exact congrArg Sum.inr (σ.apply_symm_apply l)
  refine planarEquiv_of_relabel hw hu (Equiv.refl _) (Sum.map id σ.symm) ?_
    (fun s z₁ z₂ => circleOf_permLoops D σ.symm s z₁ z₂) (fun s c => Or.inl ⟨rfl, rfl⟩)
    (fun s z => ?_) a b
  · rintro (q | l)
    · exact ⟨Sum.inl q, rfl⟩
    · exact ⟨Sum.inr (σ l), congrArg Sum.inr (σ.symm_apply_apply l)⟩
  · have h1 := h s (Sum.map id σ.symm z)
    rw [hinv] at h1
    exact h1

/-- **Removing a kink** whose loop has weight zero keeps the homology of bounded codes. -/
theorem homologyEquiv_kink {n₀ n : ℕ} (G₀ : GaussCode (Fin n₀)) (hG₀ : G₀.Planar)
    (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → ℤ) (L : Multiset ℤ)
    (hL : L.card = G.loops) (f : Fin n₀ → Fin n) (x : Fin n) (u : Bool)
    (hu : G.nxt (x, u) = (x, !u)) (hz : ω (x, u) = 0)
    (hL₀ : (L + G.killLoopWeight ω x).card = G₀.loops) (h : G₀.Embeds (G.kill x) f)
    (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b)
    (hb : (⟨n, G, hG, ω, L, hL⟩ : WeightedCode ℤ).IsBounded)
    (hb₀ : (⟨n₀, G₀, hG₀, fun q => G.killWeight ω x (f q.1, q.2),
      L + G.killLoopWeight ω x, hL₀⟩ : WeightedCode ℤ).IsBounded) :
    HomologyEquiv R ⟨n, G, hG, ω, L, hL⟩
      ⟨n₀, G₀, hG₀, fun q => G.killWeight ω x (f q.1, q.2), L + G.killLoopWeight ω x, hL₀⟩ := by
  intro w' w hw' hw
  have := hG
  have := hG₀
  obtain ⟨i, hi, hov, -, hout⟩ := G.exists_curl_of_nxt hu
  have hd : G.toPD.edge (x, i) = G.toPD.rot (x, i) := hi
  have hE : G.toPD.ErasesVia [x] G₀.toPD f fun _ => 0 :=
    GaussCode.Embeds.erasesVia (cs := [x]) h fun b => by rw [List.mem_singleton]; exact hf b
  obtain ⟨ext, φ, Z, hC, hφd, hφl, -, -⟩ := exists_isCurl_of_erasesVia_relabelDart hd hE
  have hφd' : ∀ (t : G₀.toPD.State) (c : Fin n₀) (k : ZMod 4),
      G.toPD.circleOf (ext (!G.toPD.isOver (x, i)) t) (φ (G₀.toPD.edgeOf (c, k))) =
        G.toPD.dartCircle (ext (!G.toPD.isOver (x, i)) t) (f c, k) := fun t c k => by
    rw [hφd]
    show G.toPD.dartCircle _ (f c, k + 0) = _
    rw [add_zero]
  obtain ⟨ψ, hψ⟩ := exists_uniform_cover hC.face ⟨Z, Set.notMem_empty _⟩ fun d ⟨c, hc⟩ =>
    ⟨G₀.toPD.edgeOf (c, d.2), fun t => by rw [hφd', hc]⟩
  -- the start of the loop has weight zero
  have hzero : ∀ r, G.outDart r = (x, i) ∨ G.outDart r = G.edge (x, i) → ω r = 0 := by
    intro r hr
    have h1 := G.dartOut_outDart r
    have h2 := G.dartPassage_outDart r
    have hd1 : G.dartOut (G.edge (x, i)) = !G.dartOut (x, i) := G.dartOut_edge _
    rcases hr with hr | hr <;> rw [hr] at h1 h2
    · rw [show GaussCode.slotOut (G.sgn x) i = true from h1] at hout
      rw [← h2]
      show ω (x, GaussCode.slotUpper i) = 0
      rw [show GaussCode.slotUpper i = u from hout, hz]
    · have h3 : G.dartOut (x, i) = false := by
        rw [h1] at hd1
        simpa using hd1.symm
      rw [show GaussCode.slotOut (G.sgn x) i = false from h3] at hout
      rw [← h2, show G.edge (x, i) = (x, i + 1) from hi]
      show ω (x, GaussCode.slotUpper (i + 1)) = 0
      rw [show GaussCode.slotUpper (i + 1) = u from hout, hz]
  let π : Equiv.Perm G.toPD.Dart := Equiv.swap (x, i) (G.toPD.edge (x, i))
  have hπ : ∀ v, π (π v) = v := fun v => Equiv.swap_apply_self _ _ v
  have he : ∀ v, G.toPD.edge (π v) = π (G.toPD.edge v) := edge_swap_edge _
  have hopp : ∀ t (v : G.toPD.Dart), v.1 = x →
      G.toPD.dartCircle (ext (!G.toPD.isOver (x, i)) t) (π (G.toPD.opp v)) =
        G.toPD.dartCircle (ext (!G.toPD.isOver (x, i)) t) (π v) := by
    rintro t ⟨c, k⟩ rfl
    show G.toPD.dartCircle _ (Equiv.swap _ (G.toPD.edge (c, i)) (c, k + 2)) =
      G.toPD.dartCircle _ (Equiv.swap _ (G.toPD.edge (c, i)) (c, k))
    rw [show G.toPD.edge (c, i) = (c, i + 1) from hi, swap_dart_apply, swap_dart_apply]
    exact dartCircle_swap_opp (hC.ext_κ _ t) k
  have hkept : ∀ r : Fin n × Bool, (∃ c, f c = r.1) → π (G.outDart r) = G.outDart r := by
    rintro r ⟨c, hc⟩
    have hx : r.1 ≠ x := fun hx => (hf x).1 rfl c (hc.trans hx)
    refine Equiv.swap_apply_of_ne_of_ne (fun h1 => hx (congrArg Prod.fst h1 :)) fun h1 => hx ?_
    rw [show G.toPD.edge (x, i) = (x, i + 1) from hi] at h1
    exact (congrArg Prod.fst h1 :)
  obtain ⟨σ, hσ⟩ := GaussCode.exists_perm_circleWeight (π := π)
    (kw := fun ω' => G.killWeight ω' x) (J := G.closedPassages x)
    (v := fun ω' => G.closedWeight ω' x) hC.face hφd' hφl h.2.2.1 hw'.1 hw'.2 hw.1
    (hw.2.trans (by rw [← G.killLoopWeight_eq])) (fun t z _ => hψ t z (Set.notMem_empty _)) hkept
    (fun r hr => Equiv.swap_apply_of_ne_of_ne (fun h1 => hr (hzero r (Or.inl h1)))
      fun h1 => hr (hzero r (Or.inr h1)))
    (fun t d => GaussCode.exists_outDart_circle hπ he d)
    (fun ω' r hr => by
      have e : r = (x, r.2) := Prod.ext ((hf _).2 hr) rfl
      rw [e]
      exact G.killWeight_self ω' x r.2)
    (fun ω' t C => G.sum_killWeight x ω' _
      (fun r hr => GaussCode.dartCircle_nxt he r fun v hv => hopp t v (hv.trans hr)) C)
    (h.2.2.2.trans (G.loops_kill x))
  have hW : ∀ z ∈ ({G.toPD.edgeOf (x, i)} : Set G.toPD.Edge), w' z = 0 := fun z hz' => by
    rw [Set.mem_singleton_iff.1 hz']
    exact GaussCode.edgeWeight_eq_zero hw'.1 hzero
  have hcount : ∀ v : Bool, ((Finset.univ.filter fun c => G.sgn c = v).card : ℤ) =
      (Finset.univ.filter fun c => G₀.sgn c = v).card + if G.sgn x = v then 1 else 0 := fun v => by
    rw [GaussCode.card_filter_sgn (G := G) h.1 h.2.2.1 (S := {x})
      (fun b => by rw [Finset.mem_singleton]; exact hf b) v, Finset.filter_singleton]
    split_ifs <;> simp
  have key := (planarEquiv_of_curl (R := R) hC hW
    (fun t z _ => hψ t z (Set.notMem_empty _)) (fun _ _ => rfl) (hb w' hw')
    (-((Finset.univ.filter fun c => G₀.sgn c = false).card : ℤ))
    (((Finset.univ.filter fun c => G₀.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G₀.sgn c = false).card)).trans
    (planarEquiv_of_perm (hb₀ w hw) σ hσ _ _)
  show PlanarEquiv R G.toPD w' (-((Finset.univ.filter fun c => G.sgn c = false).card : ℤ))
    (((Finset.univ.filter fun c => G.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G.sgn c = false).card) G₀.toPD w
    (-((Finset.univ.filter fun c => G₀.sgn c = false).card : ℤ))
    (((Finset.univ.filter fun c => G₀.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G₀.sgn c = false).card)
  have hover : G.toPD.isOver (x, i) = !G.sgn x := (GaussCode.toPD_isOver G (x, i)).trans hov
  have e₁ : -((Finset.univ.filter fun c => G.sgn c = false).card : ℤ) =
      -((Finset.univ.filter fun c => G₀.sgn c = false).card : ℤ) -
        if G.toPD.isOver (x, i) then 1 else 0 := by
    rw [hover, hcount]
    cases G.sgn x <;> simp
    all_goals ring
  have e₂ : ((Finset.univ.filter fun c => G.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G.sgn c = false).card =
      ((Finset.univ.filter fun c => G₀.sgn c = true).card : ℤ) -
        2 * (Finset.univ.filter fun c => G₀.sgn c = false).card +
        if G.toPD.isOver (x, i) then -2 else 1 := by
    rw [hover, hcount, hcount]
    cases G.sgn x <;> simp <;> ring
  rw [e₁, e₂]
  exact key

/-- **Removing a bigon** whose sides have weight zero from a bounded code leaves a bounded code
with the same homology. -/
theorem move_bigon {n₀ n : ℕ} (G₀ : GaussCode (Fin n₀)) (hG₀ : G₀.Planar)
    (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → ℤ) (L : Multiset ℤ)
    (hL : L.card = G.loops) (f : Fin n₀ → Fin n) (x y : Fin n) (par : Bool)
    (hs : G.sgn x ≠ G.sgn y) (hu : G.nxt (x, true) = (y, true))
    (hl : if par then G.nxt (x, false) = (y, false) else G.nxt (y, false) = (x, false))
    (hzu : ω (x, true) = 0) (hzl : ω (if par then x else y, false) = 0)
    (hL₀ : (L + G.killLoopWeight ω y +
      (G.kill y).killLoopWeight (G.killWeight ω y) x).card = G₀.loops)
    (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
    let W₀ : WeightedCode ℤ := ⟨n₀, G₀, hG₀,
      fun q => (G.kill y).killWeight (G.killWeight ω y) x (f q.1, q.2),
      L + G.killLoopWeight ω y + (G.kill y).killLoopWeight (G.killWeight ω y) x, hL₀⟩
    let W : WeightedCode ℤ := ⟨n, G, hG, ω, L, hL⟩
    W.IsBounded → W₀.IsBounded ∧ HomologyEquiv R W W₀ := by
  intro W₀ W hb
  suffices key : ∀ w' w, W.IsEdgeWeight w' → W₀.IsEdgeWeight w →
      (∀ t C, |circleWeight (W₀.code.toPD.circleOf t) w C| ≤ 1) ∧
      PlanarEquiv R W.code.toPD w' (-W.negCount) (W.posCount - 2 * W.negCount) W₀.code.toPD w
        (-W₀.negCount) (W₀.posCount - 2 * W₀.negCount) by
    refine ⟨fun w hw => ?_, fun w' w hw' hw => (key w' w hw' hw).2⟩
    obtain ⟨w', hw'⟩ := exists_isEdgeWeight W
    exact (key w' w hw' hw).1
  intro w' w hw' hw
  have := hG
  have := hG₀
  have hxy : x ≠ y := fun e => hs (by rw [e])
  obtain ⟨a, b, hab, h1, h2, hoa, hob, hpar, hax⟩ := G.exists_bigon_face hs hu hl
  have hne : a.1 ≠ b.1 := by
    rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [hxy, hxy.symm]
  have hE : G.toPD.ErasesVia [a.1, b.1] G₀.toPD f fun _ => 0 := by
    rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact GaussCode.Embeds.erasesVia (cs := [x, y]) h fun c => by
        rw [List.mem_cons, List.mem_singleton]
        exact hf c
    · refine GaussCode.Embeds.erasesVia (cs := [y, x]) (?_ : G₀.Embeds ((G.kill x).kill y) f)
        fun c => by
          rw [List.mem_cons, List.mem_singleton, or_comm]
          exact hf c
      rw [G.kill_comm hxy]
      exact h
  obtain ⟨rep, hrep⟩ := hE.exists_closed_representatives
    (List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton b.1⟩)
  obtain ⟨ext, φ, hF, hFa, hFb, hcases, hφd, hφl, -, -⟩ :=
    exists_isFace_of_bigon_relabelDart (D := G₀.toPD) (D' := G.toPD) (a := (a : G.toPD.Dart))
      (b := (b : G.toPD.Dart)) hne (h1 : G.toPD.edge (G.toPD.rot a) = b)
      (h2 : G.toPD.edge (G.toPD.rot b) = a) hE rep hrep
  have hoa' : G.toPD.isOver a = true := (GaussCode.toPD_isOver G a).trans hoa
  have hob' : G.toPD.isOver b = false := (GaussCode.toPD_isOver G b).trans hob
  obtain ⟨A, B, hB⟩ := ReidemeisterII.exists_isBigon (GaussCode.isPlanar_toPD G) hne h1 h2 hoa'
    hob'
  have hφd' : ∀ (t : G₀.toPD.State) (c : Fin n₀) (k : ZMod 4),
      G.toPD.circleOf (ext t) (φ (G₀.toPD.edgeOf (c, k))) =
        G.toPD.dartCircle (ext t) (f c, k) := fun t c k => by
    rw [hφd]
    show G.toPD.dartCircle _ (f c, k + 0) = _
    rw [add_zero]
  obtain ⟨ψ, hψ⟩ := exists_uniform_cover hF ⟨G.toPD.edgeOf a, Set.notMem_empty _⟩
    fun d ⟨c, hc⟩ => ⟨G₀.toPD.edgeOf (c, d.2), fun t => by rw [hφd', hc]⟩
  -- the starts of the sides have weight zero
  have hzero := fun r hr => GaussCode.bigon_sides_zero (r := r) hab h1 h2 hoa hob hpar hax hxy
    hzu hzl hr
  let π : Equiv.Perm G.toPD.Dart := Equiv.swap a (G.toPD.rot a) * Equiv.swap b (G.toPD.rot b)
  have hπa : ∀ k : ZMod 4, π (a.1, k) = (a.1, Equiv.swap a.2 (a.2 + 1) k) := fun k => by
    show Equiv.swap a (G.toPD.rot a) (Equiv.swap b (G.toPD.rot b) (a.1, k)) = _
    rw [show Equiv.swap b (G.toPD.rot b) (a.1, k) = (a.1, k) from
      Equiv.swap_apply_of_ne_of_ne (fun e => hne (congrArg Prod.fst e :))
        fun e => hne (congrArg Prod.fst e :)]
    exact swap_dart_apply a.1 a.2 (a.2 + 1) k
  have hπb : ∀ k : ZMod 4, π (b.1, k) = (b.1, Equiv.swap b.2 (b.2 + 1) k) := fun k => by
    show Equiv.swap a (G.toPD.rot a) (Equiv.swap b (G.toPD.rot b) (b.1, k)) = _
    rw [show Equiv.swap b (G.toPD.rot b) (b.1, k) = (b.1, Equiv.swap b.2 (b.2 + 1) k) from
      swap_dart_apply b.1 b.2 (b.2 + 1) k]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hne (congrArg Prod.fst e :).symm)
      fun e => hne (congrArg Prod.fst e :).symm
  have hfix : ∀ v : G.toPD.Dart, v ≠ a → v ≠ G.toPD.rot a → v ≠ b → v ≠ G.toPD.rot b →
      π v = v := fun v k1 k2 k3 k4 => by
    show Equiv.swap a (G.toPD.rot a) (Equiv.swap b (G.toPD.rot b) v) = v
    rw [Equiv.swap_apply_of_ne_of_ne k3 k4, Equiv.swap_apply_of_ne_of_ne k1 k2]
  have hπ : ∀ v, π (π v) = v := by
    intro v
    by_cases k1 : v.1 = a.1
    · rw [show v = (a.1, v.2) from Prod.ext k1 rfl, hπa, hπa, Equiv.swap_apply_self]
    · by_cases k2 : v.1 = b.1
      · rw [show v = (b.1, v.2) from Prod.ext k2 rfl, hπb, hπb, Equiv.swap_apply_self]
      · have e := hfix v (fun e => k1 (congrArg Prod.fst e :)) (fun e => k1 (congrArg Prod.fst e :))
          (fun e => k2 (congrArg Prod.fst e :)) fun e => k2 (congrArg Prod.fst e :)
        rw [e, e]
  have hopp : ∀ t (v : G.toPD.Dart), v.1 = x ∨ v.1 = y →
      G.toPD.dartCircle (ext t) (π (G.toPD.opp v)) = G.toPD.dartCircle (ext t) (π v) := by
    rintro t ⟨c, k⟩ hc
    have hc' : c = a.1 ∨ c = b.1 := by
      rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      exacts [hc, hc.symm]
    show G.toPD.dartCircle _ (π (c, k + 2)) = _
    rcases hc' with rfl | rfl
    · rw [hπa, hπa]
      exact dartCircle_swap_opp (hFa t) k
    · rw [hπb, hπb]
      exact dartCircle_swap_opp (hFb t) k
  have hdisj : Disjoint (G.closedPassages y) ((G.kill y).closedPassages x) :=
    Finset.disjoint_left.2 fun j hj hj' => hxy
      ((GaussCode.fst_of_mem_closedPassages hj').symm.trans
        (GaussCode.fst_of_mem_closedPassages hj))
  have hloop : (G.killLoopWeight ω y + (G.kill y).killLoopWeight (G.killWeight ω y) x) =
      ((G.closedPassages y).disjUnion ((G.kill y).closedPassages x) hdisj).val.map fun j =>
        if j.1 = y then G.closedWeight ω y j
        else (G.kill y).closedWeight (G.killWeight ω y) x j := by
    show _ = Multiset.map _ ((G.closedPassages y).val + ((G.kill y).closedPassages x).val)
    rw [Multiset.map_add, G.killLoopWeight_eq, (G.kill y).killLoopWeight_eq]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun j hj => ?_)
      (Multiset.map_congr rfl fun j hj => ?_)
    · rw [if_pos (GaussCode.fst_of_mem_closedPassages hj)]
    · rw [if_neg (fun e => hxy ((GaussCode.fst_of_mem_closedPassages hj).symm.trans e))]
  let J : Finset (Fin n × Bool) :=
    (G.closedPassages y).disjUnion ((G.kill y).closedPassages x) hdisj
  let kw := fun ω' : Fin n × Bool → ℤ => (G.kill y).killWeight (G.killWeight ω' y) x
  let v := fun (ω' : Fin n × Bool → ℤ) (j : Fin n × Bool) => if j.1 = y then G.closedWeight ω' y j
    else (G.kill y).closedWeight (G.killWeight ω' y) x j
  have hwq : ∀ p, w (G₀.toPD.edgeOf (G₀.outDart p)) = kw ω (f p.1, p.2) := hw.1
  have hwL : (Finset.univ.val.map fun l : Fin G₀.loops => w (Sum.inr l)) =
      L + J.val.map (v ω) := by
    exact hw.2.trans ((add_assoc _ _ _).trans (congrArg (L + ·) hloop))
  have hkept : ∀ r : Fin n × Bool, (∃ c, f c = r.1) → π (G.outDart r) = G.outDart r := by
    rintro r ⟨c, hc⟩
    have hx : r.1 ≠ a.1 ∧ r.1 ≠ b.1 := by
      constructor <;> intro e <;> refine (hf r.1).1 ?_ c hc <;>
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e, e1, e2]
    exact hfix _ (fun e => hx.1 (congrArg Prod.fst e :)) (fun e => hx.1 (congrArg Prod.fst e :))
      (fun e => hx.2 (congrArg Prod.fst e :)) fun e => hx.2 (congrArg Prod.fst e :)
  have hkw : ∀ ω' r, (∀ c, f c ≠ r.1) → kw ω' r = 0 := by
    intro ω' r hr
    by_cases e : r.1 = x
    · rw [show r = (x, r.2) from Prod.ext e rfl]
      exact (G.kill y).killWeight_self _ x r.2
    · obtain rfl := ((hf _).2 hr).resolve_left e
      show (G.kill r.1).killWeight _ x r = 0
      rw [GaussCode.killWeight_apply _ _ _ e,
        show (G.kill r.1).nxt r = r from GaussCode.kill_nxt_self G r.1 r.2, if_pos e]
      exact G.killWeight_self ω' r.1 r.2
  have hπω : ∀ r, ω r ≠ 0 → π (G.outDart r) = G.outDart r := fun r hr =>
    hfix _ (fun e => hr (hzero r (Or.inl (Or.inl e))))
      (fun e => hr (hzero r (Or.inl (Or.inr e)))) (fun e => hr (hzero r (Or.inr (Or.inl e))))
      fun e => hr (hzero r (Or.inr (Or.inr e)))
  have hcard : G₀.loops = G.loops + J.card := by
    show _ = _ + Finset.card (Finset.disjUnion _ _ _)
    rw [Finset.card_disjUnion, ← add_assoc, ← G.loops_kill, ← (G.kill y).loops_kill]
    exact h.2.2.2
  have hcover : ∀ (t : G₀.toPD.State) d, ∃ r, G.toPD.dartCircle (ext t) (π (G.outDart r)) =
      G.toPD.dartCircle (ext t) d :=
    fun t d => GaussCode.exists_outDart_circle hπ (edge_swap_bigon hne h1 h2) d
  have hκ : ∀ (t : G₀.toPD.State) r, ((G.nxt r).1 = x ∨ (G.nxt r).1 = y) →
      G.toPD.dartCircle (ext t) (π (G.outDart (G.nxt r))) =
        G.toPD.dartCircle (ext t) (π (G.outDart r)) := fun t r hr =>
    GaussCode.dartCircle_nxt (edge_swap_bigon hne h1 h2) r fun u hu' => hopp t u (by rwa [hu'])
  obtain ⟨σ, hσ⟩ := GaussCode.exists_perm_circleWeight (G := G) (G₀ := G₀) (π := π) (kw := kw)
    (J := J) (v := v) hF hφd' hφl h.2.2.1 hw'.1 hw'.2 hwq hwL
    (fun t z _ => hψ t z (Set.notMem_empty _)) hkept hπω hcover hkw
    (fun ω' t C => GaussCode.sum_killWeight_pair hxy ω' _ (hκ t) C hdisj) hcard
  have hFa' : ∀ t, ext t a.1 = false := fun t => by rw [hFa, hoa']; rfl
  have hFb' : ∀ t, ext t b.1 = true := fun t => by rw [hFb, hob']; rfl
  have hW : ∀ z ∈ {e : G.toPD.Edge | e = G.toPD.edgeOf a ∨ e = G.toPD.edgeOf b}, w' z = 0 := by
    rintro z (rfl | rfl)
    · refine GaussCode.edgeWeight_eq_zero hw'.1 fun r hr => hzero r ?_
      rcases hr with hr | hr
      · exact Or.inl (Or.inl hr)
      · refine Or.inr (Or.inr (hr.trans ?_))
        rw [← h2, GaussCode.edge_edge]
        rfl
    · refine GaussCode.edgeWeight_eq_zero hw'.1 fun r hr => hzero r ?_
      rcases hr with hr | hr
      · exact Or.inr (Or.inl hr)
      · refine Or.inl (Or.inr (hr.trans ?_))
        rw [← h1, GaussCode.edge_edge]
        rfl
  have hcount : ∀ v : Bool, ((Finset.univ.filter fun c => G.sgn c = v).card : ℤ) =
      (Finset.univ.filter fun c => G₀.sgn c = v).card + 1 := fun v => by
    rw [GaussCode.card_filter_sgn (G := G) h.1 h.2.2.1 (S := {x, y})
      (fun c => by rw [Finset.mem_insert, Finset.mem_singleton]; exact hf c) v,
      Finset.filter_insert, Finset.filter_singleton]
    have hy : G.sgn y = !G.sgn x := by
      revert hs
      cases G.sgn x <;> cases G.sgn y <;> decide
    cases v <;> cases hx : G.sgn x <;> simp [hy, hx]
  have hb₀ : ∀ t C, |circleWeight (G₀.toPD.circleOf t) w C| ≤ 1 := by
    intro t C
    obtain ⟨v, rfl⟩ := G₀.toPD.circleOf_surjective t C
    have e : v = Sum.map id σ (Sum.map id σ.symm v) := by
      rcases v with q | l
      · rfl
      · exact congrArg Sum.inr (σ.apply_symm_apply l).symm
    rw [e]
    refine (congrArg abs (hσ t _)).symm.trans_le ?_
    refine (congrArg abs (KhovanovB.WeightedCube.circleWeight_face (w' := w') φ ψ (hF.iff t)
      (fun z _ => hψ t z (Set.notMem_empty _)) _).symm).trans_le ?_
    exact hb w' hw' _ _
  refine ⟨hb₀, ?_⟩
  have key := (planarEquiv_of_bigon (R := R) hB hF hFa' hFb' hcases hW
    (fun t z _ => hψ t z (Set.notMem_empty _)) (fun _ _ => rfl) (hb w' hw')
    (-((Finset.univ.filter fun c => G₀.sgn c = false).card : ℤ))
    (((Finset.univ.filter fun c => G₀.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G₀.sgn c = false).card)).trans
    (planarEquiv_of_perm hb₀ σ hσ _ _)
  show PlanarEquiv R G.toPD w' (-((Finset.univ.filter fun c => G.sgn c = false).card : ℤ))
    (((Finset.univ.filter fun c => G.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G.sgn c = false).card) G₀.toPD w
    (-((Finset.univ.filter fun c => G₀.sgn c = false).card : ℤ))
    (((Finset.univ.filter fun c => G₀.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G₀.sgn c = false).card)
  have e₁ : -((Finset.univ.filter fun c => G.sgn c = false).card : ℤ) =
      -((Finset.univ.filter fun c => G₀.sgn c = false).card : ℤ) - 1 := by
    rw [hcount]
    ring
  have e₂ : ((Finset.univ.filter fun c => G.sgn c = true).card : ℤ) -
      2 * (Finset.univ.filter fun c => G.sgn c = false).card =
      ((Finset.univ.filter fun c => G₀.sgn c = true).card : ℤ) -
        2 * (Finset.univ.filter fun c => G₀.sgn c = false).card - 1 := by
    rw [hcount, hcount]
    ring
  rw [e₁, e₂]
  exact key

end WeightedCode

end Reidemeister
