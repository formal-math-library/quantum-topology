/-
Lemmas only: corners on the faces of a region.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarRefine
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitPasses
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitSampled
import Canon.Lemmas.FloerLinks.Detection.Lattice.ZoneSteps

/-!
# Corners on the faces

A region has no corner of a sign if at an edge with three squares two of its faces that show it
that sign run alike.  So do two faces that show different signs.  So in a sampled layout a face
passes tongues to faces only, and a region without corners of both signs is collared: whatever is
reached off its faces is reached without them.

When a slab is split off, the copy shows the region left the sign of its colour.  The region left
has no corner of a sign if no old face shows it that sign, or if there was none before and the
sign is not that of the copy.

## Main definitions

* `FloerLinks.Lattice.Layout.ShowsFace`, `FloerLinks.Lattice.Layout.HasNoCornerAt`

## Main results

* `FloerLinks.Lattice.Layout.isCollaredAt_of_hasNoCornerAt`
* `FloerLinks.Lattice.Layout.hasNoCornerAt_split`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSign edgeCube edgeSquare boundary_swap exists_edgeSquare
  exists_axis_of_adjacent adjacent_of_boundary_ne_zero edgeSquare_injective refinedCurve
  refinedNext)

namespace FloerLinks.Lattice.Layout

variable (L : Layout) (S : Finset Vertex) (next : Equiv.Perm Vertex)

/-- The square has a side in the region of a cube and shows it the sign, `true` for negative. -/
def ShowsFace (c : Vertex) (b : Bool) (s : Square) : Prop :=
  ∃ up, SameRegion L.sheets c (s.cubeOn up) ∧ (L.neg s == up) = b

/-- The faces of the region have no corner of the sign: of three squares at an edge off the curve
two that show it run the same way. -/
def HasNoCornerAt (c : Vertex) (b : Bool) : Prop :=
  ∀ u v (s t r : L.squares), curveChain S next u v = 0 → r ≠ s → r ≠ t →
    L.edgeValue r u v ≠ 0 → L.edgeValue s u v ≠ 0 → L.edgeValue t u v ≠ 0 →
      L.ShowsFace c b s → L.ShowsFace c b t → L.edgeValue t u v = L.edgeValue s u v

variable {L S next} {K : Set Vertex} {c : Vertex}

/-- A class of the cubes round an edge, read from one of the squares there: whether its side
cube of index `i` is in it. -/
def sideFlag (a₀₀ a₀₁ a₁₀ a₁₁ q b i : Bool) : Bool :=
  if q then (if i then (if b then a₁₁ else a₁₀) else if b then a₀₁ else a₀₀)
  else if b then (if i then a₁₁ else a₁₀) else if i then a₀₁ else a₀₀

/-- Of four squares at an edge, with a class of cubes that none of three has on both sides and the
fourth has on both or neither, two faces of the class that show it different signs run alike. -/
theorem alike_of_signs : ∀ (qx bx qy by' qz bz qw bw : Bool),
    ¬(qx = qy ∧ bx = by') → ¬(qx = qz ∧ bx = bz) → ¬(qx = qw ∧ bx = bw) →
    ¬(qy = qz ∧ by' = bz) → ¬(qy = qw ∧ by' = bw) → ¬(qz = qw ∧ bz = bw) →
    ∀ a₀₀ a₀₁ a₁₀ a₁₁ nx ny : Bool,
      let g := sideFlag a₀₀ a₀₁ a₁₀ a₁₁
      g qw bw false = g qw bw true → (g qz bz false && g qz bz true) = false →
      g qx bx false ≠ g qx bx true → g qy by' false ≠ g qy by' true →
      (nx == g qx bx false) ≠ (ny == g qy by' false) →
      ((if ny then -1 else 1) * if qy = by' then 1 else -1 : ℤ) =
        (if nx then -1 else 1) * if qx = bx then 1 else -1 := by
  intro qx bx qy by' qz bz qw bw h₁ h₂ h₃ h₄ h₅ h₆
  cases qx <;> cases bx <;> cases qy <;> cases by' <;> (try exact absurd ⟨rfl, rfl⟩ h₁) <;>
    cases qz <;> cases bz <;> (try exact absurd ⟨rfl, rfl⟩ h₂) <;>
      (try exact absurd ⟨rfl, rfl⟩ h₄) <;> cases qw <;> cases bw <;>
        first
          | exact absurd ⟨rfl, rfl⟩ h₃
          | exact absurd ⟨rfl, rfl⟩ h₅
          | exact absurd ⟨rfl, rfl⟩ h₆
          | (clear h₁ h₂ h₃ h₄ h₅ h₆; decide)

/-- The values on an edge of a layout change sign with its sense. -/
theorem edgeValue_swap (s : L.squares) (u v : Vertex) :
    L.edgeValue s v u = -L.edgeValue s u v := by
  simp [edgeValue, edgeSign, boundary_swap _ u v]

open Classical in
/-- **Two faces of different signs at an edge with three squares run alike.** -/
theorem IsSampledAt.alike_of_faces (h : L.IsSampledAt K S next) (hc : c ∉ K) {u v : Vertex}
    {s t r : L.squares} (hu : curveChain S next u v = 0) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : L.edgeValue r u v ≠ 0) (hs : L.edgeValue s u v ≠ 0) (ht : L.edgeValue t u v ≠ 0)
    {b : Bool} (hfs : L.ShowsFace c b s) (hft : L.ShowsFace c (!b) t) :
    L.edgeValue t u v = L.edgeValue s u v := by
  have hall := fun x hx => h.eq_of_three (x := x) hu hrs hrt hst hr hs ht hx
  have key : ∀ (P : Plane) (a : Vertex), L.edgeValue r a (P.normal.translate a) ≠ 0 →
      L.edgeValue s a (P.normal.translate a) ≠ 0 → L.edgeValue t a (P.normal.translate a) ≠ 0 →
      (∀ x, L.edgeValue x a (P.normal.translate a) ≠ 0 → x = r ∨ x = s ∨ x = t) →
      L.edgeValue t a (P.normal.translate a) = L.edgeValue s a (P.normal.translate a) := by
    intro P a hr hs ht hall
    obtain ⟨qr, br, er⟩ := exists_edgeSquare (right_ne_zero_of_mul hr)
    obtain ⟨qs, bs, es⟩ := exists_edgeSquare (right_ne_zero_of_mul hs)
    obtain ⟨qt, bt, et⟩ := exists_edgeSquare (right_ne_zero_of_mul ht)
    simp only at er es et
    let g : Bool → Bool → Bool → Bool := fun q b i =>
      decide (SameRegion L.sheets c (sideCube P a q i b))
    have hg : ∀ q b up, decide (SameRegion L.sheets c ((edgeSquare P a q b).cubeOn up)) =
        g q b (!up) := fun q b up => by simp only [g, cubeOn_edgeSquare_eq]
    -- a square that is there has not both sides in the region, the others have them together
    have hpres : ∀ x : L.squares, ∀ q b, edgeSquare P a q b = x →
        g q b false = false ∨ g q b true = false := fun x q b e => by
      have ht := hg q b true
      have hf := hg q b false
      rw [Bool.not_true] at ht
      rw [Bool.not_false] at hf
      rw [← ht, ← hf, decide_eq_false_iff_not, decide_eq_false_iff_not, e]
      exact not_and_or.1 fun hh => h.not_sameRegion_not hc x.2 (up := true) hh.1 hh.2
    have habs : ∀ q b, edgeSquare P a q b ∉ L.squares → g q b false = g q b true := fun q b hm => by
      have ht := hg q b true
      have hf := hg q b false
      rw [Bool.not_true] at ht
      rw [Bool.not_false] at hf
      rw [← ht, ← hf, decide_eq_decide]
      exact ⟨fun h₁ => h₁.trans (sameRegion_cubeOn hm true false),
        fun h₁ => h₁.trans (sameRegion_cubeOn hm false true)⟩
    have hface : ∀ (x : L.squares) q b b', edgeSquare P a q b = x → L.ShowsFace c b' x →
        g q b false ≠ g q b true ∧ (L.neg x == g q b false) = b' := by
      rintro x q b b' e ⟨up, hup, rfl⟩
      have h₁ : g q b (!up) = true := by rw [← hg, decide_eq_true_eq, e]; exact hup
      have h₂ : g q b up = false := by
        rw [show up = !!up from (Bool.not_not up).symm, ← hg, decide_eq_false_iff_not, e]
        exact h.not_sameRegion_not hc x.2 hup
      cases up <;> simp only [Bool.not_false, Bool.not_true] at h₁ h₂ <;> simp [h₁, h₂]
    have hne : ∀ {x y : L.squares} {q b q' b'}, x ≠ y → edgeSquare P a q b = x →
        edgeSquare P a q' b' = y → ¬(q = q' ∧ b = b') := fun hxy ex ey ⟨e₁, e₂⟩ =>
      hxy (Subtype.ext (ex.symm.trans (e₁ ▸ e₂ ▸ ey)))
    -- the fourth square is absent
    obtain ⟨qw, bw, hwr, hws, hwt⟩ : ∃ q b, ¬(q = qr ∧ b = br) ∧ ¬(q = qs ∧ b = bs) ∧
        ¬(q = qt ∧ b = bt) := by
      clear * -
      revert qr br qs bs qt bt
      decide
    have hw : edgeSquare P a qw bw ∉ L.squares := fun hm => by
      have hv : L.edgeValue ⟨_, hm⟩ a (P.normal.translate a) ≠ 0 := by
        rw [edgeValue_edgeSquare]
        split_ifs <;> simp
      rcases hall ⟨_, hm⟩ hv with e | e | e
      · exact hwr (Prod.mk.injEq .. ▸ edgeSquare_injective (a₁ := (qw, bw)) (a₂ := (qr, br))
          ((congrArg Subtype.val e).trans er.symm))
      · exact hws (Prod.mk.injEq .. ▸ edgeSquare_injective (a₁ := (qw, bw)) (a₂ := (qs, bs))
          ((congrArg Subtype.val e).trans es.symm))
      · exact hwt (Prod.mk.injEq .. ▸ edgeSquare_injective (a₁ := (qw, bw)) (a₂ := (qt, bt))
          ((congrArg Subtype.val e).trans et.symm))
    obtain ⟨fs, ns⟩ := hface s qs bs b es hfs
    obtain ⟨ft, nt⟩ := hface t qt bt _ et hft
    have hflag : ∀ q b i, sideFlag
        (decide (SameRegion L.sheets c (edgeCube P a false false)))
        (decide (SameRegion L.sheets c (edgeCube P a false true)))
        (decide (SameRegion L.sheets c (edgeCube P a true false)))
        (decide (SameRegion L.sheets c (edgeCube P a true true))) q b i = g q b i := fun q b i => by
      cases q <;> cases b <;> cases i <;> rfl
    have hval : ∀ (x : L.squares) q b, edgeSquare P a q b = x →
        L.edgeValue x a (P.normal.translate a) =
          (if L.neg x then -1 else 1) * if q = b then 1 else -1 := fun x q b e => by
      obtain ⟨x, hx⟩ := x
      subst e
      exact edgeValue_edgeSquare P a q b hx
    rw [hval t qt bt et, hval s qs bs es]
    refine alike_of_signs qs bs qt bt qr br qw bw (hne hst es et) (hne hrs.symm es er)
      (fun e => hws ⟨e.1.symm, e.2.symm⟩) (hne hrt.symm et er)
      (fun e => hwt ⟨e.1.symm, e.2.symm⟩) (fun e => hwr ⟨e.1.symm, e.2.symm⟩)
      (decide (SameRegion L.sheets c (edgeCube P a false false)))
      (decide (SameRegion L.sheets c (edgeCube P a false true)))
      (decide (SameRegion L.sheets c (edgeCube P a true false)))
      (decide (SameRegion L.sheets c (edgeCube P a true true))) (L.neg s) (L.neg t)
      ?_ ?_ ?_ ?_ ?_ <;> simp only [hflag]
    · exact habs _ _ hw
    · rcases hpres r qr br er with e | e <;> simp [e]
    · exact fs
    · exact ft
    · rw [ns, nt]
      cases b <;> simp
  obtain ⟨P, rfl | rfl⟩ :=
    exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hs))
  · exact key P u hr hs ht hall
  · simp only [fun x => edgeValue_swap (L := L) x v (P.normal.translate v), ne_eq, neg_eq_zero,
      neg_inj] at hr hs ht hall ⊢
    exact key P v hr hs ht hall

/-- If one of four squares at an edge has just one side cube in a class, another one has. -/
theorem exists_ne_sideFlag : ∀ qx bx a₀₀ a₀₁ a₁₀ a₁₁ : Bool,
    let g := sideFlag a₀₀ a₀₁ a₁₀ a₁₁
    g qx bx false ≠ g qx bx true →
      ∃ q b, ¬(q = qx ∧ b = bx) ∧ g q b false ≠ g q b true := by decide

open Classical in
/-- **A face passes tongues to faces only**, if the faces have no corner. -/
theorem IsSampledAt.faces_of_passes (h : L.IsSampledAt K S next) (hc : c ∉ K)
    (hno : ∀ b, L.HasNoCornerAt S next c b) {s t : L.squares} (hst : L.Passes S next s t)
    (hs : L.Faces c s) : L.Faces c t := by
  obtain ⟨u, v, hcv, hva, hvb, halone⟩ := hst
  replace hva : L.edgeValue s u v ≠ 0 := hva
  replace hvb : L.edgeValue t u v = -L.edgeValue s u v := hvb
  obtain ⟨up, hup⟩ := hs
  obtain ⟨y, hys, hyv, hyf⟩ : ∃ y, y ≠ s ∧ L.edgeValue y u v ≠ 0 ∧ L.Faces c y := by
    have key : ∀ (P : Plane) (a : Vertex), L.edgeValue s a (P.normal.translate a) ≠ 0 →
        ∃ y, y ≠ s ∧ L.edgeValue y a (P.normal.translate a) ≠ 0 ∧ L.Faces c y := by
      intro P a hv
      obtain ⟨q, b, e⟩ := exists_edgeSquare (right_ne_zero_of_mul hv)
      simp only at e
      let g : Bool → Bool → Bool → Bool := fun q b i =>
        decide (SameRegion L.sheets c (sideCube P a q i b))
      have hflag : ∀ q b i, sideFlag
          (decide (SameRegion L.sheets c (edgeCube P a false false)))
          (decide (SameRegion L.sheets c (edgeCube P a false true)))
          (decide (SameRegion L.sheets c (edgeCube P a true false)))
          (decide (SameRegion L.sheets c (edgeCube P a true true))) q b i = g q b i :=
        fun q b i => by cases q <;> cases b <;> cases i <;> rfl
      have hcube : ∀ q b up, (edgeSquare P a q b).cubeOn up = sideCube P a q (!up) b :=
        fun q b up => cubeOn_edgeSquare_eq P a q b up
      have hs' : g q b false ≠ g q b true := by
        have h₁ : g q b (!up) = true := by
          simp only [g, ← hcube, decide_eq_true_eq, e]; exact hup
        have h₂ : g q b (!!up) = false := by
          simp only [g, ← hcube, decide_eq_false_iff_not, e]; exact h.not_sameRegion_not hc s.2 hup
        cases up <;> simp only [Bool.not_false, Bool.not_true] at h₁ h₂ <;> simp [h₁, h₂]
      obtain ⟨q', b', hne, hq⟩ := exists_ne_sideFlag q b
        (decide (SameRegion L.sheets c (edgeCube P a false false)))
        (decide (SameRegion L.sheets c (edgeCube P a false true)))
        (decide (SameRegion L.sheets c (edgeCube P a true false)))
        (decide (SameRegion L.sheets c (edgeCube P a true true))) (by simpa only [hflag] using hs')
      simp only [hflag] at hq
      have hm : edgeSquare P a q' b' ∈ L.squares := by
        by_contra hm
        refine hq (decide_eq_decide.2 ?_)
        rw [← Bool.not_true, ← hcube, ← Bool.not_false, ← hcube]
        exact ⟨fun h₁ => h₁.trans (sameRegion_cubeOn hm true false),
          fun h₁ => h₁.trans (sameRegion_cubeOn hm false true)⟩
      refine ⟨⟨_, hm⟩, fun e' => hne ?_, ?_, ?_⟩
      · have := edgeSquare_injective (a₁ := (q', b')) (a₂ := (q, b))
          ((congrArg Subtype.val e').trans e.symm)
        simpa using this
      · rw [edgeValue_edgeSquare]
        split_ifs <;> simp
      · by_contra hnf
        have hno' : ∀ up, ¬SameRegion L.sheets c ((edgeSquare P a q' b').cubeOn up) :=
          fun up h₁ => hnf ⟨up, h₁⟩
        refine hq (decide_eq_decide.2 (iff_of_false ?_ ?_))
        · rw [← Bool.not_true, ← hcube]; exact hno' true
        · rw [← Bool.not_false, ← hcube]; exact hno' false
    obtain ⟨P, rfl | rfl⟩ :=
      exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hva))
    · exact key P u hva
    · simp only [fun x => edgeValue_swap (L := L) x v (P.normal.translate v), ne_eq,
        neg_eq_zero] at hva ⊢
      exact key P v hva
  by_cases hyt : y = t
  · exact hyt ▸ hyf
  have hts : t ≠ s := fun e => hva (by rw [e] at hvb; omega)
  have htv : L.edgeValue t u v ≠ 0 := hvb.trans_ne (neg_ne_zero.2 hva)
  obtain ⟨uy, huy⟩ := hyf
  by_cases hsign : (L.neg y == uy) = (L.neg s == up)
  · exact absurd (halone y (hno _ u v s y t hcv hts (Ne.symm hyt) htv hva hyv ⟨up, hup, rfl⟩
      ⟨uy, huy, hsign⟩)) hys
  · exact absurd (halone y (h.alike_of_faces hc hcv hts (Ne.symm hyt) hys.symm htv hva hyv
      ⟨up, hup, rfl⟩ ⟨uy, huy, Bool.eq_not_of_ne hsign⟩)) hys

open Classical in
/-- **A region without corners is collared.**  As no face passes out of the faces, the squares off
them are reached without them. -/
theorem isCollaredAt_of_hasNoCornerAt (h : L.IsSampledAt K S next) (hc : c ∉ K)
    (hno : ∀ b, L.HasNoCornerAt S next c b) : L.IsCollaredAt S next c where
  noCorner u v s t r hcv hrs hrt hr hs ht hfs hft := by
    by_cases hst : s = t
    · rw [hst]
    obtain ⟨us, hus⟩ := hfs
    obtain ⟨ut, hut⟩ := hft
    by_cases hsign : (L.neg t == ut) = (L.neg s == us)
    · exact hno _ u v s t r hcv hrs hrt hr hs ht ⟨us, hus, rfl⟩ ⟨ut, hut, hsign⟩
    · exact h.alike_of_faces hc hcv hrs hrt hst hr hs ht ⟨us, hus, rfl⟩
        ⟨ut, hut, Bool.eq_not_of_ne hsign⟩
  reach t ht := by
    obtain ⟨r, u, v, hcv, hr, hpath⟩ := h.reach t
    suffices ¬L.Faces c r ∧
        ReflTransGen (fun a b => L.Passes S next a b ∧ ¬L.Faces c b) r t from
      ⟨r, u, v, hcv, hr, this.1, this.2⟩
    induction hpath with
    | refl => exact ⟨ht, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨hr', hp⟩ := ih fun ha => ht (h.faces_of_passes hc hno hab ha)
      exact ⟨hr', hp.tail ⟨hab, ht⟩⟩

variable {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₁ : Vertex} {x : Bool}

open Classical in
/-- **The region left by a split has no corner of a sign** if none of its old faces shows it that
sign, or if there was none before and the sign is not that of the copy: the colour of the
region. -/
theorem hasNoCornerAt_split (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hc : SameRegion (L.refined M).sheets c₁ c) (hcs : c ∉ slab)
    (hcolour : ∀ (f : Square) (up : Bool), f ∉ (L.refined M).sheets →
      SameRegion (L.split M slab above).sheets c (f.cubeOn up) → f.cubeOn (!up) ∈ slab →
        above (f.cubeOn up) = x) {b : Bool}
    (hb : (∀ f : (L.split M slab above).squares, (f : Square) ∈ (L.refined M).squares →
        ¬(L.split M slab above).ShowsFace c b f) ∨
      ((L.refined M).HasNoCornerAt S next c₁ b ∧ b ≠ x)) :
    (L.split M slab above).HasNoCornerAt S next c b := by
  intro u v s t r hcv hrs hrt hr hs ht hfs hft
  by_cases hst : s = t
  · rw [hst]
  have hval : ∀ (f : (L.split M slab above).squares) (hf : (f : Square) ∈ (L.refined M).squares),
      (L.refined M).edgeValue ⟨f, hf⟩ u v = (L.split M slab above).edgeValue f u v := fun f hf => by
    simp [edgeValue, edgeSign, orientation, split_neg_of_mem hf]
  have hoff : ∀ c', SameRegion (L.split M slab above).sheets c c' →
      c' ∉ slab ∧ SameRegion (L.refined M).sheets c₁ c' := fun c' hc' =>
    ⟨fun hm => hcs (isRegion_slab.mem_of_sameRegion hc'.symm hm), hc.trans
      (ReflTransGen.mono (fun _ _ h' => (isRegionStep_split_iff.1 h').1) _ _ hc')⟩
  have hfaceOld : ∀ (f : (L.split M slab above).squares)
      (_ : (f : Square) ∈ (L.refined M).squares),
      (L.split M slab above).ShowsFace c b f → (L.refined M).ShowsFace c₁ b f :=
    fun f hf ⟨up, hup, e⟩ => ⟨up, (hoff _ hup).2, by rw [← e, split_neg_of_mem hf]⟩
  have hfaceNew : ∀ f : (L.split M slab above).squares, (f : Square) ∉ (L.refined M).squares →
      (L.split M slab above).ShowsFace c b f → b = x := by
    rintro f hf ⟨up, hup, rfl⟩
    have hchange := (mem_split.1 (show (f : Square) ∈ (L.split M slab above).sheets from f.2)
      ).resolve_left hf
    rw [ne_eq, decide_eq_decide] at hchange
    rw [split_neg_of_notMem hf]
    have := (hoff _ hup).1
    cases up
    · have hin := by_contra fun h' => hchange (iff_of_false h' this)
      rw [if_pos hin, hcolour _ false hf hup hin]
      cases x <;> rfl
    · have hin := by_contra fun h' => hchange (iff_of_false this h')
      rw [if_neg this, hcolour _ true hf hup hin]
      cases x <;> rfl
  by_cases hnew : (s : Square) ∈ (L.refined M).squares ∧ (t : Square) ∈ (L.refined M).squares
  swap
  · -- one of the two is new: a face of the copy's sign
    exfalso
    obtain ⟨hsm, hbx⟩ | ⟨htm, hbx⟩ : ((s : Square) ∉ (L.refined M).squares ∧ b = x) ∨
        ((t : Square) ∉ (L.refined M).squares ∧ b = x) := by
      rcases not_and_or.1 hnew with hh | hh
      exacts [.inl ⟨hh, hfaceNew s hh hfs⟩, .inr ⟨hh, hfaceNew t hh hft⟩]
    all_goals
      have hex := hb.resolve_right fun hh => hh.2 hbx
    · have htn : (t : Square) ∉ (L.refined M).squares := fun hh => hex t hh hft
      by_cases hrm : (r : Square) ∈ (L.refined M).squares
      · obtain ⟨-, r', hr'm, -, -, hall⟩ :=
          exists_rim_pair hM hslab hc₁ h hline s r u v hsm hrm hs hr
        rcases hall t ht with e | e | e
        exacts [hrt e.symm, htn (e ▸ hr'm), hst e.symm]
      · obtain ⟨n', -, -, hall⟩ := exists_new_pair hunate hside s u v hsm hs fun y hy hym => by
          obtain ⟨-, y', hy'm, -, -, hall⟩ :=
            exists_rim_pair hM hslab hc₁ h hline s y u v hsm hym hs hy
          rcases hall t ht with e | e | e
          exacts [htn (e ▸ hym), htn (e ▸ hy'm), hst e.symm]
        rcases hall t ht with e | e <;> rcases hall r hr with e' | e'
        exacts [hst e.symm, hst e.symm, hrs e', hrt (e'.trans e.symm)]
    · have hsn : (s : Square) ∉ (L.refined M).squares := fun hh => hex s hh hfs
      by_cases hrm : (r : Square) ∈ (L.refined M).squares
      · obtain ⟨-, r', hr'm, -, -, hall⟩ :=
          exists_rim_pair hM hslab hc₁ h hline t r u v htm hrm ht hr
        rcases hall s hs with e | e | e
        exacts [hrs e.symm, hsn (e ▸ hr'm), hst e]
      · obtain ⟨n', -, -, hall⟩ := exists_new_pair hunate hside t u v htm ht fun y hy hym => by
          obtain ⟨-, y', hy'm, -, -, hall⟩ :=
            exists_rim_pair hM hslab hc₁ h hline t y u v htm hym ht hy
          rcases hall s hs with e | e | e
          exacts [hsn (e ▸ hym), hsn (e ▸ hy'm), hst e]
        rcases hall s hs with e | e <;> rcases hall r hr with e' | e'
        exacts [hst e, hst e, hrt e', hrs (e'.trans e.symm)]
  obtain ⟨hsm, htm⟩ := hnew
  obtain ⟨hcor, -⟩ := hb.resolve_left fun hh => hh s hsm hfs
  by_cases hrm : (r : Square) ∈ (L.refined M).squares
  · rw [← hval s hsm, ← hval t htm]
    exact hcor u v ⟨s, hsm⟩ ⟨t, htm⟩ ⟨r, hrm⟩ hcv
      (fun e => hrs (Subtype.ext (congrArg Subtype.val e :)))
      (fun e => hrt (Subtype.ext (congrArg Subtype.val e :)))
      ((hval r hrm).trans_ne hr) ((hval s hsm).trans_ne hs) ((hval t htm).trans_ne ht)
      (hfaceOld s hsm hfs) (hfaceOld t htm hft)
  -- one of the two old squares at a rim has the slab over it
  exfalso
  have key : ∀ (P : Plane) (a : Vertex),
      (L.split M slab above).edgeValue r a (P.normal.translate a) ≠ 0 →
      (L.split M slab above).edgeValue s a (P.normal.translate a) ≠ 0 →
      (L.split M slab above).edgeValue t a (P.normal.translate a) ≠ 0 → False := by
    intro P a hr hs ht
    obtain ⟨qr, br, er⟩ := exists_edgeSquare (right_ne_zero_of_mul hr)
    obtain ⟨qs, bs, es⟩ := exists_edgeSquare (right_ne_zero_of_mul hs)
    obtain ⟨qt, bt, et⟩ := exists_edgeSquare (right_ne_zero_of_mul ht)
    simp only at er es et
    obtain ⟨rfl, -, -, -, htouch⟩ := exists_plane_of_old hM hslab hc₁ h hline (qn := qr) (bn := br)
      (qt := qs) (bt := bs) (P := P) (a := a) (above := above) (by rw [er]; exact r.2)
      (by rw [er]; exact hrm) (by rw [es]; exact hsm)
    obtain ⟨hqt, -⟩ := exists_plane_of_old hM hslab hc₁ h hline (qn := !qs) (bn := br)
      (qt := qt) (bt := bt) (P := P) (a := a) (above := above) (by rw [er]; exact r.2)
      (by rw [er]; exact hrm) (by rw [et]; exact htm)
    obtain rfl : qt = qs := (Bool.not_inj hqt).symm
    have hchange := (mem_split.1 (show (r : Square) ∈ (L.split M slab above).sheets from r.2)
      ).resolve_left hrm
    rw [ne_eq, decide_eq_decide, ← er] at hchange
    have hcube : ∀ y, (edgeSquare P a (!qt) br).cubeOn y =
        (edgeSquare P a qt !y).cubeOn (!br) := fun y => by
      rw [cubeOn_edgeSquare_eq, cubeOn_edgeSquare_eq, sideCube_not, Bool.not_not]
    obtain ⟨y, hy⟩ : ∃ y, (edgeSquare P a qt y).cubeOn (!br) ∈ slab := by
      by_contra hno
      push Not at hno
      exact hchange (by rw [hcube, hcube]; exact iff_of_false (hno _) (hno _))
    have nslab : ∀ f : (L.split M slab above).squares, (f : Square) ∈ (L.refined M).squares →
        (f : Square) = edgeSquare P a qt y → ¬(L.split M slab above).ShowsFace c b f := by
      rintro f hfm e ⟨up, hup, -⟩
      rw [e] at hup
      rcases Bool.eq_or_eq_not up (!br) with rfl | rfl
      · exact (hoff _ hup).1 hy
      · rw [← e] at hy hup
        exact h.not_sameRegion_not hc₁ hfm (hslab _ hy) (hoff _ hup).2
    rcases Bool.eq_or_eq_not y bs with rfl | rfl
    · exact nslab s hsm es.symm hfs
    · refine nslab t htm (et.symm.trans (congrArg _ ?_)) hft
      exact Bool.eq_not_of_ne fun e => hst (Subtype.ext (es.symm.trans (e ▸ et)))
  obtain ⟨P, rfl | rfl⟩ :=
    exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hs))
  · exact key P u hr hs ht
  · simp only [fun f => edgeValue_swap (L := L.split M slab above) f v (P.normal.translate v),
      ne_eq, neg_eq_zero] at hr hs ht
    exact key P v hr hs ht

/-- A subsquare shows the sign that its square shows. -/
theorem showsFace_refined_iff (hM : 0 < M) (hc : SameRegion L.sheets c (coarseCube M c₁)) {b : Bool}
    {s s' : Square} (h : IsSubsquare M s s') :
    (L.refined M).ShowsFace c₁ b s' ↔ L.ShowsFace c b s := by
  refine exists_congr fun up => ?_
  rw [sameRegion_refined_iff hM, h.coarseCube_cubeOn hM up, (refined_keep (L := L) hM h).1]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨hc.trans h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨hc.symm.trans h₁, h₂⟩⟩

/-- Refining makes no corner, for the refined curve. -/
theorem HasNoCornerAt.refined {b : Bool} (h : L.HasNoCornerAt S next c b) (hS : IsCurve S next)
    (hM : 0 < M) (hc : SameRegion L.sheets c (coarseCube M c₁)) :
    (L.refined M).HasNoCornerAt (refinedCurve M S next) (refinedNext M hS) c₁ b :=
  noCorner_refined hS hM (p := fun s => L.ShowsFace c b s)
    (p' := fun s => (L.refined M).ShowsFace c₁ b s)
    (fun _ _ hs hf => (showsFace_refined_iff hM hc hs).1 hf) h

end FloerLinks.Lattice.Layout
