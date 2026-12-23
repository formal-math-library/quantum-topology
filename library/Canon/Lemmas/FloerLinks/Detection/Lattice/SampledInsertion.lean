/-
Lemmas only: squares inserted in one open region keep a layout sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled

/-!
# Inserting squares in a sampled layout

In the step along a sheet new squares are put into one collared region of a sampled layout, with
the cubes `F` between them closed.  An old square on an edge with a new one faces the region and
is one of two, so passes to or from a square off the faces survive.  So besides local clauses at the
new squares only two things are needed: the squares off the faces stay within reach, as they do
in a collared region, and every square with a side in the old region is entered within such
squares from the curve or from a square off the faces
(`FloerLinks.Lattice.Layout.IsSampledInsertion.isSampledAt`); at a suture of the region both
faces are entered (`FloerLinks.Lattice.Layout.IsCollaredAt.isEntry`).
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSign TonguePasses IsSoleFreeAt SeesOneSign squareVertices
  mem_squareVertices)

namespace FloerLinks.Lattice

namespace Layout

/-- A square has a side in a region of the layout. -/
def Touches (L : Layout) (c₀ : Vertex) (s : Square) : Prop :=
  ∃ up, SameRegion L.sheets c₀ (s.cubeOn up)

/-- Three squares at an edge off the curve are all that are there. -/
theorem IsSampledAt.eq_of_three {L : Layout} {K : Set Vertex} {S : Finset Vertex}
    {next : Equiv.Perm Vertex} (h : L.IsSampledAt K S next)
    {r s t x : L.squares} {u v : Vertex}
    (hc : curveChain S next u v = 0) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : L.edgeValue r u v ≠ 0) (hs : L.edgeValue s u v ≠ 0) (ht : L.edgeValue t u v ≠ 0)
    (hx : L.edgeValue x u v ≠ 0) : x = r ∨ x = s ∨ x = t := by
  obtain ⟨a, b, -, -, -, hall⟩ := h.edges u v r hc hr
  obtain ⟨y, hy, hya, hyb⟩ : ∃ y, L.edgeValue y u v ≠ 0 ∧ y ≠ a ∧ y ≠ b := by
    by_contra hn
    push Not at hn
    have key : ∀ z, L.edgeValue z u v ≠ 0 → z = a ∨ z = b := fun z hz =>
      (eq_or_ne z a).imp id (hn z hz)
    rcases key r hr with rfl | rfl <;> rcases key s hs with rfl | rfl <;>
      rcases key t ht with rfl | rfl <;> contradiction
  have key := (hall y hy hya hyb).2
  rcases key r hr with rfl | rfl | rfl <;> rcases key s hs with rfl | rfl | rfl <;>
    rcases key t ht with rfl | rfl | rfl <;> rcases key x hx with rfl | rfl | rfl <;>
    first | contradiction | simp

variable (L L' : Layout) (S : Finset Vertex) (next : Equiv.Perm Vertex)

/-- An old square on the faces of the region is entered from outside: it has an edge of the curve,
or a square off the faces passes to it. -/
def IsEntry (c₀ : Vertex) (t : L.squares) : Prop :=
  L.Faces c₀ t ∧ ((∃ u v, curveChain S next u v ≠ 0 ∧ L.edgeValue t u v ≠ 0) ∨
    ∃ r, ¬L.Faces c₀ r ∧ L.Passes S next r t)

/-- The square is reached from an entry by passes among the squares with a side in the old
region. -/
def IsEnteredWithin (c₀ : Vertex) (t : L'.squares) : Prop :=
  ∃ (t₀ : L.squares) (t₁ : L'.squares), (t₁ : Square) = t₀ ∧ L.IsEntry S next c₀ t₀ ∧
    ReflTransGen (fun a b => L'.Passes S next a b ∧ L.Touches c₀ (b : Square)) t₁ t

open Classical in
/-- New squares inserted in the region of `c₀`, with the cubes `F` closed. -/
structure IsSampledInsertion (c₀ : Vertex) (F : Set Vertex) : Prop where
  /-- The old squares are kept. -/
  sub : L.squares ⊆ L'.squares
  /-- The old squares keep their negative sides. -/
  neg_eq : ∀ s ∈ L.squares, L'.neg s = L.neg s
  /-- The old squares keep their levels. -/
  level_eq : ∀ s ∈ L.squares, L'.level s = L.level s
  /-- The new squares are above the old ones. -/
  level_lt : ∀ n ∈ L'.squares, n ∉ L.squares → ∀ t ∈ L.squares, L'.level t < L'.level n
  /-- The new squares are off level `0`. -/
  level_ne : ∀ n ∈ L'.squares, n ∉ L.squares → L'.level n ≠ 0
  /-- The new squares lie in the region. -/
  mem_region : ∀ n ∈ L'.squares, n ∉ L.squares → ∀ up, SameRegion L.sheets c₀ (n.cubeOn up)
  /-- The new squares have a closed side. -/
  side : ∀ n ∈ L'.squares, n ∉ L.squares → ∃ up, n.cubeOn up ∈ F
  /-- The new closed cubes fill regions. -/
  regions : ∀ c c', SameRegion L'.sheets c c' → c ∈ F → c' ∈ F
  /-- No new square has an edge of the curve. -/
  off_curve : ∀ n : L'.squares, (n : Square) ∉ L.squares → ∀ u v, curveChain S next u v ≠ 0 →
    L'.edgeValue n u v = 0
  /-- An old square on an edge of a new one has a side in the region, and one other old square
  in its plane and nothing else is there. -/
  rim : ∀ (n t : L'.squares) (u v : Vertex), (n : Square) ∉ L.squares → (t : Square) ∈ L.squares →
    L'.edgeValue n u v ≠ 0 → L'.edgeValue t u v ≠ 0 → L.Touches c₀ (t : Square) ∧
      ∃ t' : L'.squares, (t' : Square) ∈ L.squares ∧ t' ≠ t ∧ L'.edgeValue t' u v ≠ 0 ∧
        (t' : Square).plane = (t : Square).plane ∧
        ∀ x, L'.edgeValue x u v ≠ 0 → x = t ∨ x = t' ∨ x = n
  /-- Where only new squares meet, two of one level are opposite and at most one more is higher,
  and then these two lie in one plane. -/
  junction : ∀ (n : L'.squares) (u v : Vertex), (n : Square) ∉ L.squares →
    L'.edgeValue n u v ≠ 0 →
    (∀ x : L'.squares, L'.edgeValue x u v ≠ 0 → (x : Square) ∉ L.squares) →
    ∃ r r' : L'.squares, L'.level r = L'.level r' ∧ L'.edgeValue r u v ≠ 0 ∧
      L'.edgeValue r' u v = -L'.edgeValue r u v ∧
      ∀ e, L'.edgeValue e u v ≠ 0 → e ≠ r → e ≠ r' →
        L'.level r < L'.level e ∧ (r : Square).plane = (r' : Square).plane ∧
          ∀ e', L'.edgeValue e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e
  /-- At a vertex of a new square off the curve just two sectors see one sign, on the two sides of
  a square. -/
  free : ∀ n : L'.squares, (n : Square) ∉ L.squares → ∀ v ∈ squareVertices (n : Square), v ∉ S →
    ∃ r : L'.squares,
      IsSoleFreeAt (fun t : L'.squares => (t : Square)) (fun t => L'.orientation t) r v
  /-- At a vertex of a new square on the curve every sector sees both signs. -/
  onCurve : ∀ n : L'.squares, (n : Square) ∉ L.squares → ∀ v ∈ squareVertices (n : Square),
    v ∈ S → ∀ o p, IsExposed L'.sheets v o p →
      ¬SeesOneSign (fun t : L'.squares => (t : Square)) (fun t => L'.orientation t) v o
  /-- Every square with a side in the old region is entered within such squares. -/
  zone : ∀ t : L'.squares, L.Touches c₀ (t : Square) → L.IsEnteredWithin L' S next c₀ t

namespace IsSampledInsertion

variable {L L' S next} {c₀ : Vertex} {K F : Set Vertex}
  (H : L.IsSampledInsertion L' S next c₀ F)

include H

/-- An old square as one of the new layout. -/
def keep (t : L.squares) : L'.squares := ⟨t, H.sub t.2⟩

/-- Old squares are different in the new layout. -/
theorem keep_inj {a b : L.squares}
    (e : H.keep a = H.keep b) : a = b :=
  Subtype.ext (congrArg Subtype.val e :)

/-- Old squares keep their values on edges. -/
theorem edgeValue_keep (t : L.squares) (u v : Vertex) :
    L'.edgeValue (H.keep t) u v = L.edgeValue t u v := by
  simp [edgeValue, edgeSign, orientation, keep, H.neg_eq t t.2]

/-- At an edge of an old square that does not touch the region all squares are old. -/
theorem mem_of_not_touches {t : L.squares} {u v : Vertex} (ht : L.edgeValue t u v ≠ 0)
    (hR : ¬L.Faces c₀ t) (x : L'.squares) (hx : L'.edgeValue x u v ≠ 0) :
    (x : Square) ∈ L.squares :=
  by_contra fun hn => hR (H.rim x (H.keep t) u v hn t.2 hx (by rwa [H.edgeValue_keep])).1

/-- A pass survives if only old squares are at the edge. -/
theorem passes_keep {a b : L.squares} {u v : Vertex} (hc : curveChain S next u v = 0)
    (ha : L.edgeValue a u v ≠ 0) (hb : L.edgeValue b u v = -L.edgeValue a u v)
    (halone : ∀ r, L.edgeValue r u v = L.edgeValue a u v → r = a)
    (hold : ∀ x : L'.squares, L'.edgeValue x u v ≠ 0 → (x : Square) ∈ L.squares) :
    L'.Passes S next (H.keep a) (H.keep b) := by
  refine ⟨u, v, hc, ?_, ?_, fun r hr => ?_⟩
  · exact (H.edgeValue_keep a u v).trans_ne ha
  · exact (H.edgeValue_keep b u v).trans (hb.trans (congrArg Neg.neg (H.edgeValue_keep a u v).symm))
  · have hr' : L'.edgeValue r u v = L.edgeValue a u v := hr.trans (H.edgeValue_keep a u v)
    have hmem := hold r (hr'.trans_ne ha)
    refine (congrArg H.keep (halone ⟨r, hmem⟩ ?_) :)
    rw [← H.edgeValue_keep]
    exact hr'

/-- A pass from or to a square off the region survives. -/
theorem passes_keep_of_not_touches {a b : L.squares} (h : L.Passes S next a b)
    (hR : ¬L.Faces c₀ a ∨ ¬L.Faces c₀ b) :
    L'.Passes S next (H.keep a) (H.keep b) := by
  obtain ⟨u, v, hc, ha, hb, halone⟩ := h
  exact H.passes_keep hc ha hb halone (hR.elim (H.mem_of_not_touches ha)
    (H.mem_of_not_touches (t := b) (hb.trans_ne (neg_ne_zero.2 ha))))

/-- In a collared region the squares off the faces stay within reach. -/
theorem reach_keep_of_not_faces (hcol : L.IsCollaredAt S next c₀) (t : L.squares)
    (ht : ¬L.Faces c₀ t) :
    ∃ r u v, curveChain S next u v ≠ 0 ∧ L'.edgeValue r u v ≠ 0 ∧
      ReflTransGen (L'.Passes S next) r (H.keep t) := by
  obtain ⟨r, u, v, hc, hr, -, hpath⟩ := hcol.reach t ht
  refine ⟨H.keep r, u, v, hc, (H.edgeValue_keep r u v).trans_ne hr, ?_⟩
  clear ht
  induction hpath with
  | refl => exact .refl
  | @tail a b _ hab ih => exact ih.tail (H.passes_keep_of_not_touches hab.1 (.inr hab.2))

variable (hout : ∀ t : L.squares, ¬L.Faces c₀ t → ∃ r u v, curveChain S next u v ≠ 0 ∧
  L'.edgeValue r u v ≠ 0 ∧ ReflTransGen (L'.Passes S next) r (H.keep t))

include hout

/-- A square with a side in the old region is within reach. -/
theorem reach_of_touches {t : L'.squares} (ht : L.Touches c₀ (t : Square)) :
    ∃ r u v, curveChain S next u v ≠ 0 ∧ L'.edgeValue r u v ≠ 0 ∧
      ReflTransGen (L'.Passes S next) r t := by
  obtain ⟨t₀, t₁, he₁, ⟨-, he⟩, hpath⟩ := H.zone t ht
  obtain rfl : H.keep t₀ = t₁ := Subtype.ext he₁.symm
  have hpath' := ReflTransGen.mono (fun _ _ h => h.1) _ _ hpath
  rcases he with ⟨u, v, hc, h₀⟩ | ⟨r, hr, hpass⟩
  · exact ⟨H.keep t₀, u, v, hc, (H.edgeValue_keep t₀ u v).trans_ne h₀, hpath'⟩
  · obtain ⟨r₀, u, v, hc, h₀, hp⟩ := hout r hr
    exact ⟨r₀, u, v, hc, h₀,
      (hp.tail (H.passes_keep_of_not_touches hpass (.inl hr))).trans hpath'⟩

omit hout in
/-- Exposed faces at a vertex off the new squares are old. -/
theorem isExposed_iff {v : Vertex}
    (hv : ∀ n : L'.squares, (n : Square) ∉ L.squares → v ∉ squareVertices (n : Square))
    (o : Octant) (p : Plane) : IsExposed L'.sheets v o p ↔ IsExposed L.sheets v o p := by
  refine ⟨fun he => ?_, fun he => H.sub he⟩
  by_contra hn
  exact hv ⟨_, he⟩ hn (mem_squareVertices.2 (vertex_octantFace v o p))

omit hout in
/-- The sectors at such a vertex are the old ones. -/
theorem sameSector_iff {v : Vertex}
    (hv : ∀ n : L'.squares, (n : Square) ∉ L.squares → v ∉ squareVertices (n : Square))
    (o o' : Octant) : SameSector L'.sheets v o o' ↔ SameSector L.sheets v o o' := by
  have e : IsOctantStep L'.sheets v = IsOctantStep L.sheets v :=
    funext fun a => funext fun b => propext <| exists_congr fun p =>
      and_congr (not_congr (H.isExposed_iff hv a p)) Iff.rfl
  rw [SameSector, e]
  rfl

omit hout in
/-- The sectors at such a vertex see the signs they saw. -/
theorem seesOneSign_iff {v : Vertex}
    (hv : ∀ n : L'.squares, (n : Square) ∉ L.squares → v ∉ squareVertices (n : Square))
    (o : Octant) :
    SeesOneSign (fun t : L'.squares => (t : Square)) (fun t => L'.orientation t) v o ↔
      SeesOneSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) v o := by
  have hss := H.sameSector_iff hv
  have hr' : Set.range (fun t : L'.squares => (t : Square)) = L'.sheets := Subtype.range_coe
  have hr : Set.range (fun t : L.squares => (t : Square)) = L.sheets := Subtype.range_coe
  have ho : ∀ t : L.squares, L'.orientation (t : Square) = L.orientation (t : Square) := fun t => by
    simp [orientation, H.neg_eq t t.2]
  refine exists_congr fun b => ⟨fun hb o' p t hs ht => ?_, fun hb o' p t hs ht => ?_⟩
  · rw [hr] at hs
    have := hb o' p (H.keep t) (by rw [hr']; exact (hss o o').2 hs) ht
    simp only [keep, ho t] at this
    exact this
  · rw [hr'] at hs
    have hmem : (t : Square) ∈ L.squares := by
      have he : IsExposed L'.sheets v o' p := show octantFace v o' p ∈ L'.sheets from ht ▸ t.2
      have e : octantFace v o' p = (t : Square) := ht.symm
      exact e ▸ (H.isExposed_iff hv o' p).1 he
    have := hb o' p ⟨t, hmem⟩ (by rw [hr]; exact (hss o o').1 hs) ht
    simp only [← ho ⟨t, hmem⟩] at this
    exact this

open Classical in
/-- **Inserted squares keep the layout sampled**, with the cubes between them closed, as soon as
the old squares off the faces stay within reach (as they do at a collared region). -/
theorem isSampledAt (h : L.IsSampledAt K S next) : L'.IsSampledAt (K ∪ F) S next where
  regions c c' hcc' hc := by
    rcases hc with hc | hc
    · refine .inl (h.regions c c' (ReflTransGen.mono (fun a b hab => ?_) _ _ hcc') hc)
      obtain ⟨s, hs, hab⟩ := hab
      exact ⟨s, fun hm => hs (H.sub hm), hab⟩
    · exact .inr (H.regions c c' hcc' hc)
  side t := by
    by_cases ht : (t : Square) ∈ L.squares
    · exact (h.side ⟨t, ht⟩).imp fun _ hu => .inl hu
    · exact (H.side t t.2 ht).imp fun _ hu => .inr hu
  curve := h.curve
  boundary u v := by
    rw [← h.boundary u v]
    refine Finset.sum_congr ?_ fun s hs => ?_
    · ext s
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hs, hl⟩ => ?_, fun ⟨hs, hl⟩ => ⟨H.sub hs, (H.level_eq s hs).trans hl⟩⟩
      have hm : s ∈ L.squares := by_contra fun hn => H.level_ne s hs hn hl
      exact ⟨hm, (H.level_eq s hm).symm.trans hl⟩
    · simp [orientation, H.neg_eq s (Finset.mem_filter.1 hs).1]
  knot u v hc := by
    obtain ⟨t₀, t₁, l₀, l₁, e₀, e₁, hall⟩ := h.knot u v hc
    refine ⟨H.keep t₀, H.keep t₁, (H.level_eq _ t₀.2).trans l₀, (H.level_eq _ t₁.2).trans l₁,
      (H.edgeValue_keep _ _ _).trans e₀, (H.edgeValue_keep _ _ _).trans e₁, fun t ht => ?_⟩
    have hm : (t : Square) ∈ L.squares := by_contra fun hn => ht (H.off_curve t hn u v hc)
    rcases hall ⟨t, hm⟩ (by rwa [← H.edgeValue_keep]) with e | e
    exacts [.inl (congrArg H.keep e :), .inr (congrArg H.keep e :)]
  edges u v t hc ht := by
    by_cases hex : ∃ n : L'.squares, (n : Square) ∉ L.squares ∧ L'.edgeValue n u v ≠ 0
    swap
    · push Not at hex
      have hm : ∀ x : L'.squares, L'.edgeValue x u v ≠ 0 → (x : Square) ∈ L.squares := fun x hx =>
        by_contra fun hn => hx (hex x hn)
      obtain ⟨r, r', hl, hr, hrr, hall⟩ :=
        h.edges u v ⟨t, hm t ht⟩ hc (by rwa [← H.edgeValue_keep])
      refine ⟨H.keep r, H.keep r', ((H.level_eq _ r.2).trans hl).trans (H.level_eq _ r'.2).symm,
        (H.edgeValue_keep _ _ _).trans_ne hr, by rw [H.edgeValue_keep, H.edgeValue_keep, hrr],
        fun e he her her' => ?_⟩
      obtain ⟨hlt, hthird⟩ := hall ⟨e, hm e he⟩ (by rwa [← H.edgeValue_keep])
        (fun e' => her (congrArg H.keep e' :))
        fun e' => her' (congrArg H.keep e' :)
      refine ⟨by rw [show L'.level (H.keep r : L'.squares) = L.level r from H.level_eq _ r.2,
          H.level_eq _ (hm e he)]; exact hlt, fun e' he' => ?_⟩
      rcases hthird ⟨e', hm e' he'⟩ (by rwa [← H.edgeValue_keep]) with q | q | q
      exacts [.inl (congrArg H.keep q :), .inr (.inl (congrArg H.keep q :)),
        .inr (.inr (congrArg H.keep q :))]
    obtain ⟨n, hn, hnv⟩ := hex
    by_cases hold : ∃ x : L'.squares, (x : Square) ∈ L.squares ∧ L'.edgeValue x u v ≠ 0
    swap
    · push Not at hold
      have hnew : ∀ x : L'.squares, L'.edgeValue x u v ≠ 0 → (x : Square) ∉ L.squares :=
        fun x hx hm => hx (hold x hm)
      obtain ⟨r, r', hl, hr, hrr, hall⟩ := H.junction n u v hn hnv hnew
      refine ⟨r, r', hl, hr, hrr, fun e he her her' => ⟨?_, (hall e he her her').2.2⟩⟩
      have := (hall e he her her').1
      have := H.level_ne r r.2 (hnew r hr)
      omega
    obtain ⟨x, hxm, hxv⟩ := hold
    obtain ⟨-, x', hxm', hxx, hxv', -, hall⟩ := H.rim n x u v hn hxm hnv hxv
    obtain ⟨r, r', hl, hr, hrr, -⟩ := h.edges u v ⟨x, hxm⟩ hc (by rwa [← H.edgeValue_keep])
    have hr' : L.edgeValue r' u v ≠ 0 := hrr.trans_ne (neg_ne_zero.2 hr)
    have hne : r ≠ r' := fun e => hr (by rw [← e] at hrr; omega)
    have key : ∀ y : L.squares, L.edgeValue y u v ≠ 0 → H.keep y = x ∨ H.keep y = x' :=
        fun y hy => by
      rcases hall (H.keep y) (by rwa [H.edgeValue_keep]) with e | e | e
      exacts [.inl e, .inr e, absurd (e ▸ y.2) hn]
    have hcover : ∀ e, L'.edgeValue e u v ≠ 0 → e = H.keep r ∨ e = H.keep r' ∨ e = n :=
        fun e he => by
      have hinj : H.keep r ≠ H.keep r' := fun q => hne (H.keep_inj q)
      rcases key r hr with a | a <;> rcases key r' hr' with b | b <;>
        first
          | exact absurd (a.trans b.symm) hinj
          | (rw [a, b]; rcases hall e he with q | q | q <;> simp [q])
    refine ⟨H.keep r, H.keep r', ((H.level_eq _ r.2).trans hl).trans (H.level_eq _ r'.2).symm,
      (H.edgeValue_keep _ _ _).trans_ne hr, by rw [H.edgeValue_keep, H.edgeValue_keep, hrr],
      fun e he her her' => ?_⟩
    have hen : e = n := ((hcover e he).resolve_left her).resolve_left her'
    refine ⟨?_, fun e' he' => hen ▸ hcover e' he'⟩
    obtain ⟨t₀, u₀, v₀, hc₀, -, -⟩ := h.reach ⟨x, hxm⟩
    obtain ⟨-, t₁, -, l₁, -⟩ := h.knot u₀ v₀ hc₀
    have := H.level_lt n n.2 hn t₁ t₁.2
    rw [H.level_eq _ t₁.2, l₁] at this
    exact max_lt (hen ▸ H.level_lt n n.2 hn r r.2) (hen ▸ this)
  flat u v r r' e hc hr hr' hl he her her' := by
    have hr₀ := hr'.trans_ne (neg_ne_zero.2 hr)
    by_cases hold : ∀ x : L'.squares, L'.edgeValue x u v ≠ 0 → (x : Square) ∈ L.squares
    · have hm := hold r hr
      have hm' := hold r' hr₀
      have hme := hold e he
      refine h.flat u v ⟨r, hm⟩ ⟨r', hm'⟩ ⟨e, hme⟩ hc (by rwa [← H.edgeValue_keep]) ?_ ?_
        (by rwa [← H.edgeValue_keep]) (fun q => her (congrArg H.keep q :))
        fun q => her' (congrArg H.keep q :)
      · rw [← H.edgeValue_keep, ← H.edgeValue_keep]; exact hr'
      · rw [← H.level_eq _ hm, ← H.level_eq _ hm']; exact hl
    push Not at hold
    obtain ⟨n, hnv, hn⟩ := hold
    by_cases hnew : ∀ x : L'.squares, L'.edgeValue x u v ≠ 0 → (x : Square) ∉ L.squares
    · obtain ⟨r₀, r₁, hl₀, -, -, hall⟩ := H.junction n u v hn hnv hnew
      have hthree : ∀ {x y : L'.squares}, L'.edgeValue x u v ≠ 0 → L'.edgeValue y u v ≠ 0 →
          x ≠ y → x ≠ r₀ → x ≠ r₁ →
          L'.level r₀ < L'.level x ∧ (y = r₀ ∨ y = r₁) := fun hx hy hxy hx₀ hx₁ => by
        obtain ⟨hlt, -, honly⟩ := hall _ hx hx₀ hx₁
        exact ⟨hlt, (honly _ hy).imp id fun q => q.resolve_right (Ne.symm hxy)⟩
      have hrr : r ≠ r' := fun q => hr (by rw [← q] at hr'; omega)
      have hmem : (r = r₀ ∨ r = r₁) ∧ (r' = r₀ ∨ r' = r₁) := by
        refine ⟨?_, ?_⟩ <;> by_contra hno <;> rw [not_or] at hno
        · obtain ⟨hlt, q | q⟩ := hthree hr hr₀ hrr hno.1 hno.2 <;> rw [q] at hl <;> omega
        · obtain ⟨hlt, q | q⟩ := hthree hr₀ hr hrr.symm hno.1 hno.2 <;>
            rw [q] at hl <;> omega
      have hplane : (r₀ : Square).plane = (r₁ : Square).plane := by
        obtain ⟨a | a, b | b⟩ := hmem <;> rw [a, b] at hrr <;>
          first
            | exact absurd rfl hrr
            | exact (hall e he (fun q => by subst q; simp_all) (fun q => by subst q; simp_all)).2.1
      obtain ⟨a | a, b | b⟩ := hmem <;> rw [a, b] at hrr ⊢ <;>
        first | exact absurd rfl hrr | exact hplane | exact hplane.symm
    push Not at hnew
    obtain ⟨t, htv, htm⟩ := hnew
    obtain ⟨-, t', htm', -, -, hplane, hall⟩ := H.rim n t u v hn htm hnv htv
    have hlt := H.level_lt n n.2 hn
    have h₁ := hlt t htm
    have h₂ := hlt t' htm'
    rcases hall r hr with a | a | a <;> rcases hall r' hr₀ with b | b | b <;>
      rw [a] at hl hr hr' ⊢ <;> rw [b] at hl hr' ⊢ <;>
        first | exact hplane.symm | exact hplane | omega
  free t v hv hvS := by
    by_cases hnew : ∃ n : L'.squares, (n : Square) ∉ L.squares ∧ v ∈ squareVertices (n : Square)
    · obtain ⟨n, hn, hvn⟩ := hnew
      exact H.free n hn v hvn hvS
    push Not at hnew
    obtain ⟨r, o, p, hr, h₁, h₂, h₃⟩ :=
      h.free ⟨t, by_contra fun hn => hnew t hn hv⟩ v hv hvS
    refine ⟨H.keep r, o, p, hr, (H.seesOneSign_iff hnew o).2 h₁, (H.seesOneSign_iff hnew _).2 h₂,
      fun o' ho' => ?_⟩
    have hr₁ : Set.range (fun t : L'.squares => (t : Square)) = L'.sheets := Subtype.range_coe
    have hr₂ : Set.range (fun t : L.squares => (t : Square)) = L.sheets := Subtype.range_coe
    have := h₃ o' ((H.seesOneSign_iff hnew o').1 ho')
    rw [hr₂] at this
    rw [hr₁, H.sameSector_iff hnew, H.sameSector_iff hnew]
    exact this
  onCurve v hvS o p hp := by
    by_cases hnew : ∃ n : L'.squares, (n : Square) ∉ L.squares ∧ v ∈ squareVertices (n : Square)
    · obtain ⟨n, hn, hvn⟩ := hnew
      exact H.onCurve n hn v hvn hvS o p hp
    push Not at hnew
    exact fun hs => h.onCurve v hvS o p ((H.isExposed_iff hnew o p).1 hp)
      ((H.seesOneSign_iff hnew o).1 hs)
  reach t := by
    by_cases ht : L.Touches c₀ (t : Square)
    · exact H.reach_of_touches hout ht
    · have hm : (t : Square) ∈ L.squares :=
        by_contra fun hn => ht ⟨true, H.mem_region t t.2 hn true⟩
      exact hout ⟨t, hm⟩ ht

end IsSampledInsertion

/-- At a suture of a collared region both faces are entered from the third square. -/
theorem IsCollaredAt.isEntry {L : Layout} {K : Set Vertex} {S : Finset Vertex}
    {next : Equiv.Perm Vertex} {c₀ : Vertex} (hcol : L.IsCollaredAt S next c₀)
    (h : L.IsSampledAt K S next) {u v : Vertex} {s t r : L.squares}
    (hc : curveChain S next u v = 0) (hne : s ≠ t) (hs : L.edgeValue s u v ≠ 0)
    (ht : L.edgeValue t u v = L.edgeValue s u v) (hr : L.edgeValue r u v = -L.edgeValue s u v)
    (hfs : L.Faces c₀ s) : L.IsEntry S next c₀ s := by
  have hrs : r ≠ s := fun e => hs (by rw [e] at hr; omega)
  have hrt : r ≠ t := fun e => hs (by rw [e, ht] at hr; omega)
  refine ⟨hfs, .inr ⟨r, hcol.not_faces hc hne hs ht hr hfs, u, v, hc,
    hr.trans_ne (neg_ne_zero.2 hs), (show L.edgeValue s u v = -L.edgeValue r u v by omega),
    fun x hx => ?_⟩⟩
  replace hx : L.edgeValue x u v = L.edgeValue r u v := hx
  rcases h.eq_of_three hc hrs hrt hne (hr.trans_ne (neg_ne_zero.2 hs)) hs (ht.trans_ne hs)
    (hx.trans_ne (hr.trans_ne (neg_ne_zero.2 hs))) with e | e | e
  · exact e
  · rw [e, hr] at hx; omega
  · rw [e, ht, hr] at hx; omega

end Layout

end FloerLinks.Lattice
