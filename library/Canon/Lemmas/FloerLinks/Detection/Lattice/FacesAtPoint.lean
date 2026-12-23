/-
Lemmas only: the faces of one sector that contain a point.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.FaceRules
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorBody
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorPotential
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Function
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Refinement.EdgeFaces
import Canon.Lemmas.FloerLinks.Detection.Refinement.Squares

/-!
# The faces of a sector at a point

Squares that come within less than one of a vertex have it as a corner.  Two faces of one acute
sector through a point inside an edge are equal or enter the edge with opposite values exactly
when they show the sector one sign.  As all faces of a sector at a vertex are chained by edges, a
property that goes over edges between such faces is the same at all faces of the sector through a
point.
-/

open Grid.Cubical Set
open FloerLinks.Detection (sidePlane)

namespace FloerLinks.Lattice

variable {sheets : Set Square} {v : Vertex} {o : Octant}

/-- **A square near a vertex has it as a corner.** -/
theorem exists_octantFace_of_close {s : Square} {y : ℝ × ℝ × ℝ} (hy : y ∈ s.carrier)
    (hv : ∀ q, |pointCoord q y - normalCoord q v| < 1) (up : Bool) :
    ∃ b : Octant, octantFace v b s.plane = s ∧ b.side s.plane = up := by
  obtain ⟨⟨x₀, y₀, z₀⟩, P⟩ := s
  obtain ⟨x, y', z⟩ := v
  have key : ∀ (a c : ℤ) (t : ℝ), (a : ℝ) ≤ t → t ≤ a + 1 → |t - c| < 1 → c = a ∨ c = a + 1 := by
    intro a c t h₁ h₂ h₃
    obtain ⟨h₄, h₅⟩ := abs_lt.1 h₃
    have : (c : ℝ) < (a + 2 : ℤ) := by push_cast; linarith
    have : c < a + 2 := by exact_mod_cast this
    have : ((a - 1 : ℤ) : ℝ) < c := by push_cast; linarith
    have : a - 1 < c := by exact_mod_cast this
    omega
  have eq' : ∀ (a c : ℤ) (t : ℝ), (a : ℝ) ≤ t → t ≤ a → |t - c| < 1 → c = a := by
    intro a c t h₁ h₂ h₃
    obtain ⟨h₄, h₅⟩ := abs_lt.1 h₃
    have : (c : ℝ) < (a + 1 : ℤ) := by push_cast; linarith
    have : c < a + 1 := by exact_mod_cast this
    have : ((a - 1 : ℤ) : ℝ) < c := by push_cast; linarith
    have : a - 1 < c := by exact_mod_cast this
    omega
  have h₁ := fun q => (mem_carrier_iff.1 hy).1 q
  have h₂ := fun q => (mem_carrier_iff.1 hy).2 q
  cases P
  · refine ⟨(decide (x = x₀), decide (y' = y₀), up), ?_, rfl⟩
    have a₁ := key x₀ x _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .yz).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .yz).2) (hv .yz)
    have a₂ := key y₀ y' _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xz).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xz).2) (hv .xz)
    have a₃ := eq' z₀ z _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xy).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord, Plane.normal] using (h₂ .xy).2) (hv .xy)
    rcases a₁ with rfl | rfl <;> rcases a₂ with rfl | rfl <;>
      simp [octantFace, a₃]
  · refine ⟨(decide (x = x₀), up, decide (z = z₀)), ?_, rfl⟩
    have a₁ := key x₀ x _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .yz).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .yz).2) (hv .yz)
    have a₂ := eq' y₀ y' _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xz).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord, Plane.normal] using (h₂ .xz).2) (hv .xz)
    have a₃ := key z₀ z _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xy).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xy).2) (hv .xy)
    rcases a₁ with rfl | rfl <;> rcases a₃ with rfl | rfl <;>
      simp [octantFace, a₂]
  · refine ⟨(up, decide (y' = y₀), decide (z = z₀)), ?_, rfl⟩
    have a₁ := eq' x₀ x _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .yz).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord, Plane.normal] using (h₂ .yz).2) (hv .yz)
    have a₂ := key y₀ y' _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xz).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xz).2) (hv .xz)
    have a₃ := key z₀ z _ (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xy).1)
      (by simpa [Square.cubeOn, pointCoord, normalCoord] using (h₁ .xy).2) (hv .xy)
    rcases a₂ with rfl | rfl <;> rcases a₃ with rfl | rfl <;>
      simp [octantFace, a₁]

/-- The cube on a side of a square that has the vertex as a corner. -/
theorem cubeOn_eq_octantCube {s : Square} {up : Bool} {b : Octant}
    (h : octantFace v b s.plane = s) (hb : b.side s.plane = up) :
    s.cubeOn up = octantCube v b := by
  rw [← hb, ← cubeOn_octantFace v b s.plane, h]

namespace Layout

variable {L : Layout} {c₀ : Vertex}

/-- **Two faces of a sector through a point inside an edge** run opposite there exactly when
they show the sector one sign. -/
theorem exists_edgeValue_of_faces (hac : ∀ w, IsAcuteAt L.sheets w) {s t : L.squares}
    {us ut : Bool} (hsec : InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut))
    (hne : s ≠ t) {m : ℝ × ℝ × ℝ} (hms : m ∈ (s : Square).carrier)
    (hmt : m ∈ (t : Square).carrier) {r : Plane} {n : ℤ} (h₁ : (n : ℝ) < pointCoord r m)
    (h₂ : pointCoord r m < n + 1) :
    ∃ u w, L.edgeValue s u w ≠ 0 ∧ L.edgeValue t u w ≠ 0 ∧
      (L.sideFactor s us = L.sideFactor t ut ↔ L.edgeValue t u w = -L.edgeValue s u w) := by
  set v := cubeAt m
  have hclose : ∀ q, |pointCoord q m - normalCoord q v| < 1 := fun q => by
    have e : normalCoord q v = ⌊pointCoord q m⌋ := by cases q <;> rfl
    rw [e, abs_lt]
    constructor <;> linarith [Int.floor_le (pointCoord q m), Int.lt_floor_add_one (pointCoord q m)]
  have hn : normalCoord r v = n := by
    have e : normalCoord r v = ⌊pointCoord r m⌋ := by cases r <;> rfl
    rw [e, Int.floor_eq_iff]
    exact ⟨h₁.le, h₂⟩
  -- the octant of each face is ahead along the edge
  have data : ∀ (s : Square) (up : Bool), m ∈ s.carrier → ∃ b q, b.side r = true ∧
      sidePlane r q = s.plane ∧ s = octantFace v b (sidePlane r q) ∧
        b.side (sidePlane r q) = up ∧ s.cubeOn up = octantCube v b := by
    intro s up hm
    obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close hm hclose up
    have hcube := cubeOn_eq_octantCube hb hbu
    have hrs : s.plane ≠ r := by
      rintro rfl
      obtain ⟨b', P⟩ := s
      have k₁ := (mem_carrier_iff.1 hm).1 P
      have k₂ := (mem_carrier_iff.1 hm).2 P
      have : ((normalCoord P b' : ℤ) : ℝ) = pointCoord P m := by
        cases P <;> simp [Square.cubeOn, normalCoord, Plane.normal, pointCoord] at k₁ k₂ ⊢ <;>
          linarith [k₁.1, k₂.2]
      rw [← this] at h₁ h₂
      have : n < normalCoord P b' := by exact_mod_cast h₁
      have : normalCoord P b' < n + 1 := by exact_mod_cast h₂
      omega
    obtain ⟨q, hq⟩ := Detection.exists_sidePlane_eq hrs
    refine ⟨b, q, ?_, hq, by rw [hq, hb], by rw [hq, hbu], hcube⟩
    have hc : m ∈ closedCube (s.cubeOn up) := mem_closedCube_of_mem_carrier hm up
    obtain ⟨k₁, k₂⟩ := hc r
    rw [hcube, normalCoord_octantCube, hn] at k₁ k₂
    cases hb' : b.side r
    · exfalso
      simp [hb'] at k₂
      linarith
    · rfl
  obtain ⟨b, q, hbr, -, hs, hbu, hbc⟩ := data s us hms
  obtain ⟨b', q', hb'r, -, ht, hb'u, hb'c⟩ := data t ut hmt
  rw [hbc, hb'c, inSector_iff hac] at hsec
  have hes : IsExposed L.sheets v b (sidePlane r q) := show octantFace v b _ ∈ L.sheets from
    hs ▸ s.2
  have het : IsExposed L.sheets v b' (sidePlane r q') := show octantFace v b' _ ∈ L.sheets from
    ht ▸ t.2
  have hval : ∀ (x : L.squares) c p, c.side r = true →
      (x : Square) = octantFace v c (sidePlane r p) →
      L.edgeValue x v (r.normal.translate v) ≠ 0 := fun x c p hc hx => by
    rw [edgeValue, Detection.edgeSign_eq_of_octantFace hc hx]
    split_ifs <;> simp
  refine ⟨v, r.normal.translate v, hval s b q hbr hs, hval t b' q' hb'r ht, ?_⟩
  rcases Detection.eq_or_edgeTurn_ne (hac v) hsec hbr hb'r hes het with ⟨rfl, rfl⟩ | hturn
  · exact absurd (Subtype.ext (hs.trans ht.symm)) hne
  rw [edgeValue, edgeValue, ← Detection.status_eq_iff_of_edgeTurn_ne hbr hb'r
    (sq := fun x : L.squares => (x : Square)) (τ := fun x => L.orientation x) hs ht hturn,
    negSide_orientation, negSide_orientation, hbu, hb'u]
  unfold sideFactor
  cases us <;> cases ut <;> cases L.neg (s : Square) <;> cases L.neg (t : Square) <;> norm_num

/-- **Faces of one sector on the two sides of a square** do not exist. -/
theorem up_eq_of_inSector (hac : ∀ w, IsAcuteAt L.sheets w) {s : Square} (hs : s ∈ L.sheets)
    {us ut : Bool} (hsec : InSector L.sheets (s.cubeOn us) (s.cubeOn ut)) : us = ut := by
  by_contra hne
  obtain rfl : ut = !us := Bool.eq_not.2 (Ne.symm hne)
  have hy : (ofCoord fun q => (normalCoord q s.base : ℝ)) ∈ s.carrier := by
    refine mem_carrier_iff.2 ?_
    constructor <;> intro q <;> obtain ⟨b, P⟩ := s <;> cases P <;> cases q <;>
      simp [ofCoord, pointCoord, Square.cubeOn, normalCoord, Plane.normal]
  have hclose : ∀ q, |pointCoord q (ofCoord fun q => (normalCoord q s.base : ℝ)) -
      normalCoord q s.base| < 1 := fun q => by
    cases q <;> simp [ofCoord, pointCoord]
  obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close hy hclose us
  have h₁ := cubeOn_eq_octantCube hb hbu
  have h₂ : s.cubeOn (!us) = octantCube s.base (b.flip s.plane) :=
    cubeOn_eq_octantCube (by rw [octantFace_flip, hb]) (by rw [Octant.side_flip_self, hbu])
  rw [h₁, h₂, inSector_iff hac, (hac _).sameSector_flip_iff] at hsec
  exact hsec (show octantFace s.base b s.plane ∈ L.sheets from hb.symm ▸ hs)

open Classical in
/-- **A property that goes over edges is the same at the faces of a sector through a point.**
Where two of the faces show different signs, it holds. -/
theorem iff_of_inSector (hac : ∀ w, IsAcuteAt L.sheets w) {y : ℝ × ℝ × ℝ}
    {S : L.squares → Bool → Prop}
    (hstep : ∀ (s t : L.squares) us ut u w, L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut → s ≠ t →
      y ∈ (s : Square).carrier → y ∈ (t : Square).carrier →
      InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut) →
      L.edgeValue s u w ≠ 0 → L.edgeValue t u w ≠ 0 →
      (L.sideFactor s us = L.sideFactor t ut ↔ L.edgeValue t u w = -L.edgeValue s u w) →
        (S s us ↔ S t ut) ∧ (L.sideFactor s us ≠ L.sideFactor t ut → S s us))
    {s t : L.squares} {us ut : Bool} (hs : L.IsFaceOf c₀ s us) (ht : L.IsFaceOf c₀ t ut)
    (hsec : InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut))
    (hys : y ∈ (s : Square).carrier) (hyt : y ∈ (t : Square).carrier) :
    (S s us ↔ S t ut) ∧ (L.sideFactor s us ≠ L.sideFactor t ut → S s us) := by
  by_cases hst : s = t
  · subst hst
    obtain rfl := up_eq_of_inSector hac hs.1 hsec
    exact ⟨Iff.rfl, fun h => absurd rfl h⟩
  by_cases hin : ∃ (r : Plane) (n : ℤ), (n : ℝ) < pointCoord r y ∧ pointCoord r y < n + 1
  · obtain ⟨r, n, h₁, h₂⟩ := hin
    obtain ⟨u, w, hu, hw, hiff⟩ := exists_edgeValue_of_faces hac hsec hst hys hyt h₁ h₂
    exact hstep s t us ut u w hs ht hst hys hyt hsec hu hw hiff
  -- the point is a vertex
  push Not at hin
  set v := cubeAt y
  have hv : ∀ q, pointCoord q y = normalCoord q v := fun q => by
    have e : normalCoord q v = ⌊pointCoord q y⌋ := by cases q <;> rfl
    rw [e]
    refine le_antisymm (le_of_not_gt fun h => ?_) (Int.floor_le _)
    exact (hin q _ h).not_gt (Int.lt_floor_add_one _)
  have hclose : ∀ q, |pointCoord q y - normalCoord q v| < 1 := fun q => by simp [hv q]
  obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close hys hclose us
  obtain ⟨b', hb', hb'u⟩ := exists_octantFace_of_close hyt hclose ut
  have hbc := cubeOn_eq_octantCube hb hbu
  have hb'c := cubeOn_eq_octantCube hb' hb'u
  rw [hbc, hb'c, inSector_iff hac] at hsec
  -- mark the side of the sector negative on all of its faces
  let neg' : Square → Bool := fun x =>
    decide (∃ a p, SameSector L.sheets v b a ∧ octantFace v a p = x ∧
      IsExposed L.sheets v a p ∧ a.side p = true)
  have hneg : ∀ a p, SameSector L.sheets v b a → IsExposed L.sheets v a p →
      IsNegFace L.sheets neg' v a p := fun a p ha he => by
    refine ⟨he, ?_⟩
    cases hp : a.side p
    · rw [decide_eq_false_iff_not]
      rintro ⟨a', p', ha', hx, he', hp'⟩
      obtain rfl : p' = p := by
        have := congrArg Square.plane hx
        rwa [plane_octantFace, plane_octantFace] at this
      have := hac v a' a p' (ha'.symm.trans ha) he' he
      rw [hp, hp'] at this
      exact Bool.noConfusion this
    · exact decide_eq_true ⟨a, p, ha, rfl, he, hp⟩
  have hes : IsExposed L.sheets v b (s : Square).plane := show octantFace v b _ ∈ L.sheets from
    hb.symm ▸ s.2
  have het : IsExposed L.sheets v b' (t : Square).plane := show octantFace v b' _ ∈ L.sheets from
    hb'.symm ▸ t.2
  have hchain := (hac v).reflTransGen_edgeJoinedAt (neg := neg') hsec (hneg b _ .refl hes)
    (hneg b' _ hsec het) fun a a' p p' ha ha' _ he' _ => hneg a' p' ha' he'
  -- the property along the chain
  let face : Octant × Plane → Square := fun x => octantFace v x.1 x.2
  suffices key : ∀ x, Relation.ReflTransGen (EdgeJoinedAt L.sheets neg' v)
      (b, (s : Square).plane) x → SameSector L.sheets v b x.1 ∧ ∃ hx : face x ∈ L.squares,
        (S s us ↔ S ⟨face x, hx⟩ (x.1.side x.2)) ∧
          (L.sideFactor s us ≠ L.sideFactor (face x) (x.1.side x.2) → S s us) by
    obtain ⟨-, hx, h⟩ := key _ hchain
    have e : (⟨face (b', (t : Square).plane), hx⟩ : L.squares) = t := Subtype.ext hb'
    rw [e, show face (b', (t : Square).plane) = (t : Square) from hb'] at h
    simpa [hb'u] using h
  intro x hx
  induction hx with
  | refl =>
    have hb' : face (b, (s : Square).plane) ∈ L.squares := by
      change octantFace v b (s : Square).plane ∈ L.squares
      rw [hb]; exact s.2
    refine ⟨.refl, hb', ?_⟩
    have e : (⟨face (b, (s : Square).plane), hb'⟩ : L.squares) = s := Subtype.ext hb
    rw [e, show face (b, (s : Square).plane) = (s : Square) from hb]
    simp only [hbu, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_self]
  | @tail x z _ hxz ih =>
    obtain ⟨hxs, hxm, hiff, hdiff⟩ := ih
    obtain ⟨hz, r, hxr, hzr, hsteps⟩ := hxz
    have hzs : SameSector L.sheets v b z.1 := hxs.trans (Relation.ReflTransGen.mono
      (fun _ _ ⟨q, _, hq, e⟩ => ⟨q, hq, e⟩) _ _ hsteps)
    have hside : x.1.side r = z.1.side r := by
      clear hz hiff hdiff hxm hxs hzs
      generalize z.1 = w at hsteps ⊢
      induction hsteps with
      | refl => rfl
      | @tail c d _ hcd ih =>
        obtain ⟨q, hq, -, rfl⟩ := hcd
        rw [ih, Octant.side_flip_of_ne _ hq.symm]
    refine ⟨hzs, hz.1, ?_⟩
    by_cases hsame : face x = face z
    · have hp : x.2 = z.2 := by
        simpa only [face, plane_octantFace] using congrArg Square.plane hsame
      have hx' : x.1.side x.2 = z.1.side z.2 := by
        rw [hp]
        exact hac v _ _ _ (hxs.symm.trans hzs) (hp ▸ (show IsExposed L.sheets v x.1 x.2 from hxm))
          hz.1
      have e : (⟨face z, hz.1⟩ : L.squares) = ⟨face x, hxm⟩ := Subtype.ext hsame.symm
      rw [e, ← hsame, ← hx']
      exact ⟨hiff, hdiff⟩
    -- a point inside the common edge
    have hreg : ∀ a p, SameSector L.sheets v b a → IsExposed L.sheets v a p →
        L.IsFaceOf c₀ (octantFace v a p) (a.side p) := fun a p ha he => by
      refine ⟨he, ?_⟩
      rw [cubeOn_octantFace]
      refine (hbc ▸ hs.2 : SameRegion L.sheets c₀ (octantCube v b)).trans ha.sameRegion
    have hmem : ∀ a p, p ≠ r → a.side r = x.1.side r → ∀ c ∈ [0, (1 : ℝ) / 2],
        ofCoord (fun q => (normalCoord q v : ℝ) +
          if q = r then (if x.1.side r then c else -c) else 0) ∈
          (octantFace v a p).carrier := by
      intro a p hp ha c hc
      have hc01 : 0 ≤ c ∧ c ≤ 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> norm_num
      have hcube : ∀ a' : Octant, a'.side r = x.1.side r →
          ofCoord (fun q => (normalCoord q v : ℝ) +
            if q = r then (if x.1.side r then c else -c) else 0) ∈
              closedCube (octantCube v a') := by
        intro a' ha' q
        rw [normalCoord_octantCube, pointCoord_ofCoord]
        by_cases hq : q = r
        · subst hq
          rw [if_pos rfl, ha']
          cases x.1.side q <;> simp <;> constructor <;> linarith
        · rw [if_neg hq]
          cases a'.side q <;> simp
      have e₁ := cubeOn_octantFace v a p
      have e₂ := cubeOn_octantFace v (a.flip p) p
      rw [octantFace_flip, Octant.side_flip_self] at e₂
      have k₁ := hcube a ha
      have k₂ := hcube (a.flip p) (by rw [Octant.side_flip_of_ne _ hp.symm, ha])
      refine mem_carrier_iff.2 ?_
      cases hs' : a.side p <;> rw [hs'] at e₁ e₂
      · exact ⟨e₂.symm ▸ k₂, e₁.symm ▸ k₁⟩
      · exact ⟨e₁.symm ▸ k₁, e₂.symm ▸ k₂⟩
    have hy0 : ofCoord (fun q => (normalCoord q v : ℝ) +
        if q = r then (if x.1.side r then (0 : ℝ) else -0) else 0) = y :=
      ext_pointCoord fun q => by rw [pointCoord_ofCoord, hv q]; simp
    have hsec' : InSector L.sheets ((face x).cubeOn (x.1.side x.2))
        ((face z).cubeOn (z.1.side z.2)) := by
      rw [cubeOn_octantFace, cubeOn_octantFace, inSector_iff hac]
      exact hxs.symm.trans hzs
    obtain ⟨u, w, hu, hw, hiff'⟩ := exists_edgeValue_of_faces hac (s := ⟨face x, hxm⟩)
      (t := ⟨face z, hz.1⟩) hsec' (fun e => hsame (congrArg Subtype.val e))
      (hmem x.1 x.2 hxr rfl (1 / 2) (by simp)) (hmem z.1 z.2 hzr hside.symm (1 / 2) (by simp))
      (r := r) (n := normalCoord r v - if x.1.side r then 0 else 1)
      (by rw [pointCoord_ofCoord, if_pos rfl]; cases x.1.side r <;> simp <;> linarith)
      (by rw [pointCoord_ofCoord, if_pos rfl]; cases x.1.side r <;> simp <;> linarith)
    obtain ⟨hxz, hxzd⟩ := hstep ⟨face x, hxm⟩ ⟨face z, hz.1⟩ _ _ u w (hreg _ _ hxs hxm)
      (hreg _ _ hzs hz.1) (fun e => hsame (congrArg Subtype.val e))
      (hy0 ▸ hmem x.1 x.2 hxr rfl 0 (by simp)) (hy0 ▸ hmem z.1 z.2 hzr hside.symm 0 (by simp))
      hsec' hu hw hiff'
    refine ⟨hiff.trans hxz, fun hne => ?_⟩
    by_cases hfx : L.sideFactor s us = L.sideFactor (face x) (x.1.side x.2)
    · exact hiff.2 (hxzd (hfx ▸ hne))
    · exact hdiff hfx

end Layout

end FloerLinks.Lattice
