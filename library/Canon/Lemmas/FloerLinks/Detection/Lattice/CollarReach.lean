/-
Lemmas only: old squares stay within reach when a strip of a refined layout is cut off.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineReach
import Canon.Lemmas.FloerLinks.Detection.Lattice.SampledInsertion

/-!
# Reach through a collar

A collar is inserted in a refined layout, with rims that cut off strips next to the sutures of the
region, in bands of width `w` along the sides of the old squares.  With `T` ranking the old
squares by the rims outside them, tongues still pass to no higher rank.  Old paths through deep
subsquares leave a square by columns of rank `0`.
So the old squares off the faces of the region stay within reach
through old squares alone: what `FloerLinks.Lattice.Layout.IsSampledInsertion.isSampledAt`
asks, and the part of `FloerLinks.Lattice.Layout.IsCollaredAt` on old squares once a collar
covers the faces.  On the faces the deep subsquares stay within reach too.  Nothing here takes the
collar to be an insertion, as the entries of the region are found with these lemmas.

## Main results

* `FloerLinks.Lattice.Layout.reach_deep_of_strip`
* `FloerLinks.Lattice.Layout.reach_of_strip`
* `FloerLinks.Lattice.Layout.isEnteredWithin_of_reach`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (sidePlane)

namespace FloerLinks.Lattice

namespace Layout

variable {L L₁ L' : Layout} {M : ℕ} {S₀ S : Finset Vertex} {next₀ next : Equiv.Perm Vertex}
  {c₀ : Vertex}

/-- A subsquare has a side in a region of the refined sheets exactly when all the subsquares of
its square have. -/
theorem touches_iff_of_isSubsquare (hM : 0 < M)
    (hS : ∀ s', s' ∈ L₁.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    {s f g : Square} (hf : IsSubsquare M s f) (hg : IsSubsquare M s g) :
    L₁.Touches c₀ f ↔ L₁.Touches c₀ g := by
  have e : L₁.sheets = subsheets M L.sheets := Set.ext fun x => hS x
  refine exists_congr fun up => ?_
  rw [e, sameRegion_subsheets_iff hM, sameRegion_subsheets_iff hM, hf.coarseCube_cubeOn hM,
    hg.coarseCube_cubeOn hM]

/-- Old squares have their values on edges in a larger layout. -/
theorem edgeValue_of_subset (hle : L₁.squares ⊆ L'.squares)
    (hkeep : ∀ s ∈ L₁.squares, L'.neg s = L₁.neg s) (t : L₁.squares) (u v : Vertex) :
    L'.edgeValue ⟨t, hle t.2⟩ u v = L₁.edgeValue t u v := by
  simp [edgeValue, Detection.edgeSign, orientation, hkeep t t.2]

/-- A pass survives in a larger layout if no new square at its edge runs along with it. -/
theorem passes_of_subset (hle : L₁.squares ⊆ L'.squares)
    (hkeep : ∀ s ∈ L₁.squares, L'.neg s = L₁.neg s) {a b : L₁.squares} {u v : Vertex}
    (hc : curveChain S next u v = 0) (ha : L₁.edgeValue a u v ≠ 0)
    (hb : L₁.edgeValue b u v = -L₁.edgeValue a u v)
    (halone : ∀ r, L₁.edgeValue r u v = L₁.edgeValue a u v → r = a)
    (hnew : ∀ n : L'.squares, (n : Square) ∉ L₁.squares →
      L'.edgeValue n u v ≠ L₁.edgeValue a u v) :
    L'.Passes S next ⟨a, hle a.2⟩ ⟨b, hle b.2⟩ := by
  refine ⟨u, v, hc, (edgeValue_of_subset hle hkeep a u v).trans_ne ha,
    (edgeValue_of_subset hle hkeep b u v).trans (hb.trans
      (congrArg Neg.neg (edgeValue_of_subset hle hkeep a u v).symm)), fun r hr => ?_⟩
  have hr' : L'.edgeValue r u v = L₁.edgeValue a u v :=
    hr.trans (edgeValue_of_subset hle hkeep a u v)
  by_cases hm : (r : Square) ∈ L₁.squares
  · have e : (⟨r, hm⟩ : L₁.squares) = a := halone _ (by
      rw [← hr', ← edgeValue_of_subset hle hkeep ⟨r, hm⟩ u v])
    exact Subtype.ext (congrArg Subtype.val e :)
  · exact absurd hr' (hnew r hm)

section Strip

variable (hle : L₁.squares ⊆ L'.squares) (hkeep : ∀ s ∈ L₁.squares, L'.neg s = L₁.neg s) {w : ℕ}
  (hw : 2 * w < M) (hS : ∀ s', s' ∈ L₁.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
  (hneg : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → L₁.neg s' = L.neg s)
  (hoff : ∀ P a, ¬(OnCoarse M a (sidePlane P true) ∧ OnCoarse M a (sidePlane P false)) →
    curveChain S next a (P.normal.translate a) = 0)
  (hsub : ∀ P u k, k < M → curveChain S next (subedgePoint M P u k)
    (P.normal.translate (subedgePoint M P u k)) = curveChain S₀ next₀ u (P.normal.translate u))
  (hreach : ∀ t, ∃ r u v, curveChain S₀ next₀ u v ≠ 0 ∧ L.edgeValue r u v ≠ 0 ∧
    ReflTransGen (L.Passes S₀ next₀) r t)
  (T : Square → ℕ)
  (hstrip : ∀ (n : L'.squares) (a b : L₁.squares) (u v : Vertex), (n : Square) ∉ L₁.squares →
    L₁.edgeValue a u v ≠ 0 → L₁.edgeValue b u v = -L₁.edgeValue a u v →
      L'.edgeValue n u v = L₁.edgeValue a u v → T a < T b)
  (hband : IsBandRank M w L.sheets T)
  (hcross : ∀ s t : L.squares, L.Passes S₀ next₀ s t → ∃ σ τ k l,
    IsFallingColumn M w T s σ k ∧ IsFallingColumn M w T t τ l ∧ T (columnAt M s σ k 0) = 0 ∧
      ∃ f g : L₁.squares, (f : Square) = columnAt M s σ k 0 ∧
      (g : Square) = columnAt M t τ l 0 ∧ L'.Passes S next ⟨f, hle f.2⟩ ⟨g, hle g.2⟩)

include hkeep hw hS hneg hoff hsub hreach hstrip hband hcross

/-- **The deep subsquares stay within reach of a collar's strip**, on the faces and off them.
Steps are only lost to a higher rank `T`, which keeps to bands of width `w`, and at every coarse
pass one step between ends of falling columns leaving at rank `0` is kept. -/
theorem reach_deep_of_strip (t : L.squares) (f : L₁.squares)
    (hf : IsDeepSubsquare M w (t : Square) f) :
    ∃ r u v, curveChain S next u v ≠ 0 ∧ L'.edgeValue r u v ≠ 0 ∧ (r : Square) ∈ L₁.squares ∧
      ReflTransGen (fun a b => L'.Passes S next a b ∧ (b : Square) ∈ L₁.squares) r
        ⟨f, hle f.2⟩ := by
  classical
  have hM0 : 0 < M := by omega
  let Q : Square → Square → Prop := fun a b =>
    ∃ ha : a ∈ L₁.squares, ∃ hb : b ∈ L₁.squares,
      L'.Passes S next ⟨a, hle ha⟩ ⟨b, hle hb⟩
  have hnext : ∀ s ∈ L.sheets, ∀ a b, IsNextSubsquare M s a b → T b ≤ T a → Q a b := by
    intro s hs a b hab hT
    obtain ⟨ha, hb, u, v, hc, hva, hvb, honly⟩ :=
      passes_of_isNextSubsquare (S' := S) (next' := next) hM0 hS hneg hoff hs hab
    exact ⟨ha, hb, passes_of_subset hle hkeep hc hva hvb honly fun n hn hn' =>
      absurd (hstrip n ⟨a, ha⟩ ⟨b, hb⟩ u v hn hva hvb hn') (not_lt.2 hT)⟩
  obtain ⟨r, u, v, hc, hr, hpath⟩ := hreach t
  obtain ⟨a, ⟨ha, u', v', hc', hv'⟩, hpa⟩ :=
    exists_reach_deep hw (C := L.sheets) (T := T) (Q := Q) (g := (f : Square))
      (P := fun a b => ∃ ha : a ∈ L.squares, ∃ hb : b ∈ L.squares,
        L.Passes S₀ next₀ ⟨a, ha⟩ ⟨b, hb⟩)
      (start₀ := fun a => ∃ ha : a ∈ L.squares, ∃ u v,
        curveChain S₀ next₀ u v ≠ 0 ∧ L.edgeValue ⟨a, ha⟩ u v ≠ 0)
      (start := fun a => ∃ ha : a ∈ L₁.squares, ∃ u v, curveChain S next u v ≠ 0 ∧
        L'.edgeValue ⟨a, hle ha⟩ u v ≠ 0)
      (fun _ _ ⟨ha, hb, _⟩ => ⟨ha, hb⟩) hnext hband
      (fun a b ⟨ha, hb, hab⟩ => by
        obtain ⟨σ, τ, k, l, hk, hl, hkT, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, hxy⟩ := hcross _ _ hab
        exact ⟨σ, τ, k, l, hk, hl, hkT, hx, hy, hxy⟩)
      (fun a ⟨ha, hv⟩ => by
        obtain ⟨σ, hσ⟩ := exists_subedge_start hS hneg hsub ha hv
        obtain ⟨k, hk⟩ := hband.column a ha σ
        obtain ⟨hx, u', v', hc', hv'⟩ := hσ k (by have := hk.1.2; omega)
        exact ⟨ha, σ, k, hk, hx, u', v', hc',
          (edgeValue_of_subset hle hkeep ⟨_, hx⟩ u' v').trans_ne hv'⟩)
      ⟨r.2, u, v, hc, hr⟩
      (hpath.lift (fun x : L.squares => (x : Square)) fun a b hab => ⟨a.2, b.2, hab⟩)
      hf
  have conv : ∀ b, ReflTransGen Q a b → ∀ hb : b ∈ L₁.squares,
      ReflTransGen (fun x y => L'.Passes S next x y ∧ (y : Square) ∈ L₁.squares)
        ⟨a, hle ha⟩ ⟨b, hle hb⟩ := fun b hab => by
    induction hab with
    | refl => exact fun _ => .refl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, _, hp⟩ := hxy
      exact fun hy => (ih hx).tail ⟨hp, hy⟩
  exact ⟨⟨a, hle ha⟩, u', v', hc', hv', ha, conv _ hpa f.2⟩

/-- **The old squares off the faces stay within reach of a collar's strip**: there no rim runs. -/
theorem reach_of_strip
    (hrim : ∀ (n : L'.squares) (t : L₁.squares) (u v : Vertex), (n : Square) ∉ L₁.squares →
      L'.edgeValue n u v ≠ 0 → L₁.edgeValue t u v ≠ 0 → L₁.Faces c₀ t)
    (f : L₁.squares) (hf : ¬L₁.Faces c₀ f) :
    ∃ r u v, curveChain S next u v ≠ 0 ∧ L'.edgeValue r u v ≠ 0 ∧ (r : Square) ∈ L₁.squares ∧
      ReflTransGen (fun a b => L'.Passes S next a b ∧ (b : Square) ∈ L₁.squares) r
        ⟨f, hle f.2⟩ := by
  classical
  have hM0 : 0 < M := by omega
  let Q : Square → Square → Prop := fun a b =>
    ∃ ha : a ∈ L₁.squares, ∃ hb : b ∈ L₁.squares,
      L'.Passes S next ⟨a, hle ha⟩ ⟨b, hle hb⟩
  obtain ⟨t, ht, htf⟩ := (hS f).1 f.2
  have hk₀ : IsDeep M w w := ⟨le_rfl, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : L₁.squares, (g : Square) = subsquareAt M t w w :=
    ⟨⟨_, (hS _).2 ⟨t, ht,
      (isSubsquare_iff_exists_subsquareAt hM0).2 ⟨w, w, by omega, by omega, rfl⟩⟩⟩, rfl⟩
  obtain ⟨r, u, v, hc, hv, hr, hpath⟩ := reach_deep_of_strip hle hkeep hw hS hneg hoff hsub hreach
    T hstrip hband hcross ⟨t, ht⟩ g ⟨w, w, hk₀, hk₀, hg⟩
  have hdeep₀ : ∀ x, IsSubsquare M t x → IsDeepSubsquare M 0 t x := fun x hx => by
    obtain ⟨i, j, hi, hj, rfl⟩ := (isSubsquare_iff_exists_subsquareAt hM0).1 hx
    exact ⟨i, j, ⟨i.zero_le, hi⟩, ⟨j.zero_le, hj⟩, rfl⟩
  have hpf : ReflTransGen Q (g : Square) f :=
    reflTransGen_deep (fun x y _ _ hxy => by
      obtain ⟨hx, hy, u, v, hc, hvx, hvy, honly⟩ :=
        passes_of_isNextSubsquare (S' := S) (next' := next) hM0 hS hneg hoff ht hxy
      exact ⟨hx, hy, passes_of_subset hle hkeep hc hvx hvy honly fun n hn hn' =>
        hf ((touches_iff_of_isSubsquare hM0 hS hxy.isSubsquare.1 htf).1
          (hrim n ⟨x, hx⟩ u v hn (hn'.trans_ne hvx) hvx))⟩)
      (hdeep₀ _ (hg ▸ (isSubsquare_iff_exists_subsquareAt hM0).2
        ⟨w, w, by omega, by omega, rfl⟩)) (hdeep₀ _ htf)
  have conv : ∀ b, ReflTransGen Q (g : Square) b → ∀ hb : b ∈ L₁.squares,
      ReflTransGen (fun x y => L'.Passes S next x y ∧ (y : Square) ∈ L₁.squares)
        ⟨g, hle g.2⟩ ⟨b, hle hb⟩ := fun b hab => by
    induction hab with
    | refl => exact fun _ => .refl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, _, hp⟩ := hxy
      exact fun hy => (ih hx).tail ⟨hp, hy⟩
  exact ⟨r, u, v, hc, hv, hr, hpath.trans (conv _ hpf f.2)⟩

end Strip

/-- **A square reached from the curve is entered within the region.**  The last time its path comes
from a square off the region is a pass between old squares. -/
theorem isEnteredWithin_of_reach (hle : L₁.squares ⊆ L'.squares)
    (hkeep : ∀ s ∈ L₁.squares, L'.neg s = L₁.neg s)
    (hcurve : ∀ n : L'.squares, (n : Square) ∉ L₁.squares → ∀ u v, curveChain S next u v ≠ 0 →
      L'.edgeValue n u v = 0)
    (hnew : ∀ n : L'.squares, (n : Square) ∉ L₁.squares → L₁.Touches c₀ (n : Square))
    (hrim : ∀ (n : L'.squares) (t : L₁.squares) (u v : Vertex), (n : Square) ∉ L₁.squares →
      L'.edgeValue n u v ≠ 0 → L₁.edgeValue t u v ≠ 0 → L₁.Faces c₀ t)
    {r t : L'.squares} {u v : Vertex} (hc : curveChain S next u v ≠ 0)
    (hr : L'.edgeValue r u v ≠ 0) (hpath : ReflTransGen (L'.Passes S next) r t)
    (ht : L₁.Touches c₀ (t : Square)) : L₁.IsEnteredWithin L' S next c₀ t := by
  induction hpath with
  | refl =>
    have hm : (r : Square) ∈ L₁.squares := by_contra fun hn => hr (hcurve r hn u v hc)
    exact ⟨⟨r, hm⟩, r, rfl, ⟨ht, .inl ⟨u, v, hc,
      (edgeValue_of_subset hle hkeep ⟨r, hm⟩ u v).symm.trans_ne hr⟩⟩, .refl⟩
  | @tail a b _ hab ih =>
    by_cases ha : L₁.Touches c₀ (a : Square)
    · obtain ⟨t₀, t₁, h₁, h₂, h₃⟩ := ih ha
      exact ⟨t₀, t₁, h₁, h₂, h₃.tail ⟨hab, ht⟩⟩
    · have hma : (a : Square) ∈ L₁.squares := by_contra fun hn => ha (hnew a hn)
      obtain ⟨u', v', hc', hva, hvb, halone⟩ := hab
      have hva' : L₁.edgeValue ⟨a, hma⟩ u' v' ≠ 0 :=
        (edgeValue_of_subset hle hkeep ⟨a, hma⟩ u' v').symm.trans_ne hva
      have hmb : (b : Square) ∈ L₁.squares := by_contra fun hn =>
        ha (hrim b ⟨a, hma⟩ u' v' hn (hvb.trans_ne (neg_ne_zero.2 hva)) hva')
      refine ⟨⟨b, hmb⟩, b, rfl, ⟨ht, .inr ⟨⟨a, hma⟩, ha, u', v', hc', hva',
        ?_, fun x hx => ?_⟩⟩, .refl⟩
      · exact (edgeValue_of_subset hle hkeep ⟨b, hmb⟩ u' v').symm.trans (hvb.trans
          (congrArg Neg.neg (edgeValue_of_subset hle hkeep ⟨a, hma⟩ u' v')))
      · have e := halone ⟨x, hle x.2⟩ ((edgeValue_of_subset hle hkeep x u' v').trans (hx.trans
          (edgeValue_of_subset hle hkeep ⟨a, hma⟩ u' v').symm))
        exact Subtype.ext (congrArg Subtype.val e :)

end Layout

end FloerLinks.Lattice
