/-
Interior links after a collapse, and cycles seen from a part.
-/
import Canon.LinkPoly.FoamEvaluation.LinkModel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Iterate

/-!
# Collapsing part of a link

Collapsing points of degree two to one point of degree two, so that every edge left has one
preimage, keeps a graph the link of an interior point.  The classes of a map of a set are those of
the map of first returns to a part that every orbit meets.

## Main results

* `FloerLinks.LinkCollapse.isInteriorLink_of_collapse`: collapses keep interior links.
* `FloerLinks.LinkCollapse.card_quot_return`: classes are classes of first returns.
-/

open GlFoam SimpleGraph

namespace FloerLinks.LinkCollapse

section Graph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : V → W)

/-- A walk goes to a walk through the images of its points. -/
theorem exists_walk_image (hhom : ∀ x y, G.Adj x y → φ x = φ y ∨ H.Adj (φ x) (φ y)) {x y : V}
    (p : G.Walk x y) : ∃ q : H.Walk (φ x) (φ y), ∀ w ∈ q.support, ∃ z ∈ p.support, φ z = w := by
  induction p with
  | @nil a => exact ⟨.nil, fun w hw => ⟨a, by simp, by simpa [eq_comm] using hw⟩⟩
  | @cons a b c h p ih =>
    obtain ⟨q, hq⟩ := ih
    have up : ∀ w ∈ q.support, ∃ z ∈ (Walk.cons h p).support, φ z = w := fun w hw =>
      let ⟨z, hz, e⟩ := hq w hw
      ⟨z, by simp [hz], e⟩
    rcases hhom a b h with e | h'
    · refine ⟨q.copy e.symm rfl, fun w hw => up w (by simpa using hw)⟩
    · refine ⟨.cons h' q, fun w hw => ?_⟩
      rcases List.mem_cons.1 (by simpa using hw) with rfl | hw
      exacts [⟨a, by simp, rfl⟩, up w hw]

/-- **Collapses keep interior links.**  The map is onto, sends edges to edges or points, every
edge has one preimage, and over the point `c` of degree two, the one place where points are
identified, all points have degree two. -/
theorem isInteriorLink_of_collapse {c : W} (hG : IsInteriorLink G) (hsurj : Function.Surjective φ)
    (hhom : ∀ x y, G.Adj x y → φ x = φ y ∨ H.Adj (φ x) (φ y))
    (hone : ∀ u w, H.Adj u w → ∃ x y, G.Adj x y ∧ φ x = u ∧ φ y = w ∧
      ∀ x' y', G.Adj x' y' → φ x' = u → φ y' = w → x' = x ∧ y' = y)
    (hfib : ∀ x y, φ x = φ y → x = y ∨ φ x = c)
    (hc : (H.neighborSet c).ncard = 2) (hdeg : ∀ x, φ x = c → (G.neighborSet x).ncard = 2) :
    IsInteriorLink H := by
  obtain ⟨hconn, h2, hbr, hnum, hwalk⟩ := hG
  -- away from `c` the degrees are kept
  have keep : ∀ x, φ x ≠ c → (G.neighborSet x).ncard = (H.neighborSet (φ x)).ncard := by
    intro x hx
    refine Set.ncard_congr (fun y _ => φ y) (fun y hy => ?_) (fun y y' hy hy' e => ?_)
      fun w hw => ?_
    · exact (hhom x y hy).resolve_left fun e =>
        (G.ne_of_adj hy) ((hfib x y e).resolve_right hx)
    · have hadj := (hhom x y hy).resolve_left fun e' =>
        (G.ne_of_adj hy) ((hfib x y e').resolve_right hx)
      obtain ⟨u, w, -, -, -, huniq⟩ := hone _ _ hadj
      exact (huniq x y hy rfl rfl).2.trans (huniq x y' hy' rfl e.symm).2.symm
    · obtain ⟨u, y, hadj, hu, hy, -⟩ := hone _ _ hw
      obtain rfl : x = u := ((hfib u x hu).resolve_right fun e => hx (hu ▸ e)).symm
      exact ⟨y, hadj, hy⟩
  have hbranch : branchPoints H = φ '' branchPoints G := by
    ext w
    obtain ⟨x, rfl⟩ := hsurj w
    constructor
    · intro hw
      have hxc : φ x ≠ c := fun e => by
        have : (H.neighborSet (φ x)).ncard = 3 := hw
        rw [e, hc] at this; omega
      exact ⟨x, (keep x hxc).trans hw, rfl⟩
    · rintro ⟨z, hz, e⟩
      have hzc : φ z ≠ c := fun e' => by
        have : (G.neighborSet z).ncard = 3 := hz
        rw [hdeg z e'] at this; omega
      show (H.neighborSet (φ x)).ncard = 3
      rw [← e, ← keep z hzc]
      exact hz
  have binj : Set.InjOn φ (branchPoints G) := fun x hx y hy e =>
    (hfib x y e).resolve_right fun e' => by
      have : (G.neighborSet x).ncard = 3 := hx
      rw [hdeg x e'] at this; omega
  refine ⟨?_, fun w => ?_, fun e he => ?_, ?_, ?_⟩
  · have : Nonempty W := hconn.nonempty.map φ
    refine ⟨fun u w => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨y, rfl⟩ := hsurj w
    obtain ⟨p⟩ := hconn.preconnected x y
    exact ⟨(exists_walk_image φ hhom p).choose⟩
  · obtain ⟨x, rfl⟩ := hsurj w
    by_cases hx : φ x = c
    · exact Or.inl (hx ▸ hc)
    · rw [← keep x hx]; exact h2 x
  · induction e with
    | h u w =>
      obtain ⟨x, y, hadj, hxu, hyw, huniq⟩ := hone u w he
      have hr := hbr s(x, y) hadj
      rw [isBridge_iff, not_not] at hr ⊢
      obtain ⟨p⟩ := hr
      obtain ⟨q, -⟩ := exists_walk_image (H := H.deleteEdges {s(u, w)}) φ (fun a b hab => by
        rw [deleteEdges_adj] at hab
        refine (hhom a b hab.1).imp_right fun h => ?_
        rw [deleteEdges_adj]
        refine ⟨h, fun hm => hab.2 ?_⟩
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hm) with ⟨ea, eb⟩ | ⟨ea, eb⟩
        · obtain ⟨rfl, rfl⟩ := huniq a b hab.1 ea eb
          rfl
        · obtain ⟨rfl, rfl⟩ := huniq b a hab.1.symm eb ea
          exact Sym2.eq_swap) p
      exact ⟨q.copy hxu hyw⟩
  · rw [hbranch, binj.ncard_image]
    exact hnum
  · rw [hbranch]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    obtain ⟨p, hp⟩ := hwalk x hx y hy fun e => hne (congrArg φ e)
    obtain ⟨q, hq⟩ := exists_walk_image φ hhom p
    refine ⟨q, fun w hw hwb => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hq w hw
    obtain ⟨b, hb, e⟩ := hwb
    have hbz : b = z := (hfib b z e).resolve_right fun e' => by
      have : (G.neighborSet b).ncard = 3 := hb
      rw [hdeg b e'] at this; omega
    exact (hp z hz (hbz ▸ hb)).imp (congrArg φ) (congrArg φ)

end Graph

section Return

variable {X S : Type*} {f : X → X} {ι : S → X} {e : S → S}

/-- **Classes of first returns.**  When every orbit meets the part and each point of the part comes
back first at the image under `e`, the map and `e` have as many classes. -/
theorem card_quot_return (hι : Function.Injective ι) (hhit : ∀ x, ∃ n, f^[n] x ∈ Set.range ι)
    (hret : ∀ s, ∃ n, 0 < n ∧ f^[n] (ι s) = ι (e s) ∧
      ∀ i, 0 < i → i < n → f^[i] (ι s) ∉ Set.range ι) :
    Nat.card (Quot fun x y => y = f x) = Nat.card (Quot fun s t => t = e s) := by
  classical
  let hit : X → S := fun x => (Nat.find_spec (hhit x)).choose
  have hit_spec : ∀ x, ι (hit x) = f^[Nat.find (hhit x)] x := fun x =>
    (Nat.find_spec (hhit x)).choose_spec
  have hit_eq : ∀ x s n, f^[n] x = ι s → (∀ i < n, f^[i] x ∉ Set.range ι) → hit x = s := by
    intro x s n hn hlt
    refine hι ((hit_spec x).trans ?_)
    rw [(Nat.find_eq_iff (hhit x)).2 ⟨⟨s, hn.symm⟩, hlt⟩, hn]
  have walk : ∀ n x, Quot.mk (fun x y => y = f x) (f^[n] x) = Quot.mk _ x := by
    intro n
    induction n with
    | zero => exact fun x => rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, ih]
      exact (Quot.sound (r := fun x y => y = f x) (a := x) rfl).symm
  let toS : Quot (fun x y => y = f x) → Quot fun s t => t = e s :=
    Quot.lift (fun x => Quot.mk _ (hit x)) (by
      rintro x _ rfl
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨s, rfl⟩ := hx
        rw [hit_eq _ s 0 rfl fun i hi => absurd hi (Nat.not_lt_zero i)]
        obtain ⟨n, hn, hs, hlt⟩ := hret s
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [hit_eq (f (ι s)) (e s) m (by rw [← Function.iterate_succ_apply]; exact hs) fun i hi =>
          by rw [← Function.iterate_succ_apply]; exact hlt (i + 1) (by omega) (by omega)]
        exact Quot.sound rfl
      · obtain ⟨m, hm⟩ : ∃ m, Nat.find (hhit x) = m + 1 :=
          ⟨Nat.find (hhit x) - 1, by
            have : Nat.find (hhit x) ≠ 0 := fun h0 => hx (by
              have := Nat.find_spec (hhit x)
              rwa [h0] at this)
            omega⟩
        rw [hit_eq (f x) (hit x) m (by rw [← Function.iterate_succ_apply, hit_spec, hm])
          fun i hi => by
            rw [← Function.iterate_succ_apply]
            exact Nat.find_min (hhit x) (by omega)])
  let toX : Quot (fun s t => t = e s) → Quot fun x y => y = f x :=
    Quot.lift (fun s => Quot.mk _ (ι s)) (by
      rintro s _ rfl
      obtain ⟨n, -, hs, -⟩ := hret s
      rw [← hs, walk])
  refine Nat.card_congr ⟨toS, toX, fun q => ?_, fun q => ?_⟩
  · induction q using Quot.ind with
    | mk x =>
      show Quot.mk _ (ι (hit x)) = Quot.mk _ x
      rw [hit_spec, walk]
  · induction q using Quot.ind with
    | mk s =>
      show Quot.mk _ (hit (ι s)) = Quot.mk _ s
      rw [hit_eq _ s 0 rfl fun i hi => absurd hi (Nat.not_lt_zero i)]

end Return

end FloerLinks.LinkCollapse
