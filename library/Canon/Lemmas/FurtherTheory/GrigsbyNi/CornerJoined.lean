/-
Lemmas only: a copy of the development in Detection/Lattice/CornerJoined
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineVertex
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefinedValues
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRank
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.Fan
import Canon.Lemmas.FloerLinks.Detection.Refinement.Exact
import Canon.Lemmas.FloerLinks.Detection.Refinement.SoleFree
import Canon.Lemmas.FloerLinks.Detection.Tongue.PushFlip

/-!
# Corners at the suture

After a refinement the subsquare at a coarse vertex of a square there has the values of the square
on the edges at the vertex, and no other fine square has any there.  So passes round the vertex are
passes between corner subsquares, and the corner subsquare of a face of an open mixed sector is
joined to an entry through the corner subsquares of faces of its sign, if all these have ranks no
lower.

## Main results

* `FurtherTheory.GrigsbyNi.exists_joined_corner`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (refinedCurve refinedNext scaled IsPiece SeesOneSign edgeSign
  edgePoint)

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice

/-- The boundary of a face at a vertex on an edge there does not depend on the vertex. -/
theorem boundary_octantFace_eq_at (v v' : Vertex) (o o' : Lattice.Octant) (p r : Plane) :
    (octantFace v o p).boundary v (edgeEnd v o' r) =
      (octantFace v' o p).boundary v' (edgeEnd v' o' r) := by
  set d : Vertex := ⟨v.x - v'.x, v.y - v'.y, v.z - v'.z⟩
  have hv : v = d.translate v' := by simp [d, Vertex.translate]
  have hw : edgeEnd v o' r = d.translate (edgeEnd v' o' r) := by
    rw [hv]; cases r <;> simp [edgeEnd, Vertex.translate] <;> ring
  have hf : octantFace v o p = ⟨d.translate (octantFace v' o p).base, p⟩ := by
    rw [hv]; cases p <;> simp [octantFace, Vertex.translate] <;> constructor <;> ring
  have key : ∀ (b u w : Vertex),
      (⟨d.translate b, p⟩ : Square).boundary (d.translate u) (d.translate w) =
        (⟨b, p⟩ : Square).boundary u w := fun b u w => by
    have h₁ : (⟨d.translate b, p⟩ : Square).middle₁ = d.translate (⟨b, p⟩ : Square).middle₁ := by
      cases p <;> simp [Square.middle₁, Vertex.translate, add_assoc, add_comm (1 : ℤ)]
    have h₂ : (⟨d.translate b, p⟩ : Square).top = d.translate (⟨b, p⟩ : Square).top := by
      cases p <;> simp [Square.top, Vertex.translate, add_assoc, add_comm (1 : ℤ)]
    have h₃ : (⟨d.translate b, p⟩ : Square).middle₂ = d.translate (⟨b, p⟩ : Square).middle₂ := by
      cases p <;> simp [Square.middle₂, Vertex.translate, add_assoc, add_comm (1 : ℤ)]
    simp [Square.boundary, edgeChain, h₁, h₂, h₃, translate_inj]
  rw [hw, hf, hv, key]
  cases p <;> rfl

/-- The first piece of an edge at a vertex. -/
theorem isPiece_edgeEnd {M : ℕ} (hM : 0 < M) (v : Vertex) (o : Lattice.Octant) (r : Plane) :
    IsPiece M v (edgeEnd v o r) (scaled M v) (edgeEnd (scaled M v) o r) := by
  refine ⟨?_, 0, hM, by simp, ?_⟩
  · cases r <;> simp only [Adjacent, edgeEnd] <;> split_ifs <;> simp
  · obtain ⟨x, y, z⟩ := v
    obtain ⟨i, j, k⟩ := o
    cases r <;> cases i <;> cases j <;> cases k <;>
      simp [edgePoint, scaled, edgeEnd]

/-- The corner subsquare at a coarse vertex. -/
theorem isSubsquare_corner_iff {M : ℕ} (hM : 0 < M) (v : Vertex) (o : Lattice.Octant) (p : Plane)
    (s : Square) : IsSubsquare M s (octantFace (scaled M v) o p) ↔ s = octantFace v o p := by
  obtain ⟨hc, hon⟩ := FloerLinks.Detection.coarseCube_scaled hM v
  rw [isSubsquare_octantFace_iff hM, hc, coarseOctant_eq_self hon]
  exact and_iff_right (hon p)

namespace Layout

open FloerLinks.Lattice.Layout

variable {L : Layout} {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex} {M : ℕ}
  {slab : Finset Vertex} {above : Vertex → Bool}

/-- The corner subsquare of a square at a vertex has its values on the edges there. -/
theorem edgeValue_corner (hM : 0 < M) {t : L.squares} {t' : (L.refined M).squares} {v : Vertex}
    {o : Lattice.Octant} {p : Plane} (ht : (t : Square) = octantFace v o p)
    (ht' : (t' : Square) = octantFace (scaled M v) o p) (o' : Lattice.Octant) (r : Plane) :
    (L.refined M).edgeValue t' (scaled M v) (edgeEnd (scaled M v) o' r) =
      L.edgeValue t v (edgeEnd v o' r) := by
  have hkeep : (L.refined M).neg t' = L.neg t :=
    (refined_keep (L := L) hM (show IsSubsquare M t t' by
      rw [ht, ht']; exact (isSubsquare_corner_iff hM v o p _).2 rfl)).1
  have hor : (L.refined M).orientation t' = L.orientation t := by
    unfold orientation
    rw [hkeep, ht, ht']
    cases p <;> rfl
  rw [edgeValue, edgeValue, edgeSign, edgeSign, hor, ht, ht', boundary_octantFace_eq_at _ v]

/-- **A pass round a vertex is one between corner subsquares.** -/
theorem PassesAt.corner (hM : 0 < M) (hS : IsCurve S next) {v : Vertex} {a b : L.squares}
    (hab : (Layout.PassesAt L) S next v a b) {oa ob : Lattice.Octant} {pa pb : Plane}
    (ha : (a : Square) = octantFace v oa pa) (hb : (b : Square) = octantFace v ob pb)
    {a' b' : (L.refined M).squares} (ha' : (a' : Square) = octantFace (scaled M v) oa pa)
    (hb' : (b' : Square) = octantFace (scaled M v) ob pb) :
    (L.refined M).Passes (refinedCurve M S next) (refinedNext M hS) a' b' := by
  obtain ⟨w, hc, hne, hopp, huniq⟩ := hab
  obtain ⟨r, -, rfl⟩ := FloerLinks.Detection.exists_axis_of_boundary_ne_zero
    (o := oa) (p := pa) (v := v) (w := w) (by rw [← ha]; exact right_ne_zero_of_mul hne)
  have hea := edgeValue_corner hM ha ha' oa r
  refine ⟨scaled M v, edgeEnd (scaled M v) oa r, ?_, hea.trans_ne hne, ?_, fun x hx => ?_⟩
  · rw [FloerLinks.Detection.curveChain_refined_of_piece hS (isPiece_edgeEnd hM v oa r), hc]
  · change (L.refined M).edgeValue b' _ _ = -(L.refined M).edgeValue a' _ _
    rw [edgeValue_corner hM hb hb' oa r, hea, hopp]
  change (L.refined M).edgeValue x _ _ = (L.refined M).edgeValue a' _ _ at hx
  have hxne : (L.refined M).edgeValue x (scaled M v) (edgeEnd (scaled M v) oa r) ≠ 0 := by
    rw [hx, hea]; exact hne
  obtain ⟨ox, hox, -, -⟩ := FloerLinks.exists_octantFace_eq
    (FloerLinks.Detection.mem_squareVertices.1
      (FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero
        (right_ne_zero_of_mul hxne))) true
  obtain ⟨s, hs, hsx⟩ := (mem_refined hM _).1 x.2
  have hox' : octantFace (scaled M v) ox (x : Square).plane = (x : Square) := hox
  rw [← hox', isSubsquare_corner_iff hM] at hsx
  have hxs := edgeValue_corner hM (t := ⟨s, hs⟩) hsx hox.symm oa r
  obtain rfl : (⟨s, hs⟩ : L.squares) = a := huniq _ (by rw [← hxs, hx, hea])
  apply Subtype.ext
  have e : octantFace v ox (x : Square).plane = octantFace v oa pa := hsx.symm.trans ha
  obtain rfl : (x : Square).plane = pa := by
    simpa [plane_octantFace] using congrArg Square.plane e
  rw [← hox', ha']
  rcases FloerLinks.Detection.eq_or_eq_flip_of_octantFace_eq e with rfl | rfl
  · rfl
  · rw [octantFace_flip]

open Classical in
/-- **The corner subsquare of a face of an open mixed sector is joined to an entry** through
corner subsquares of faces of its sign, if these have no lower rank. -/
theorem exists_joined_corner (hM : 0 < M) (h : L.IsSampledAt K S next) {c₁ : Vertex} {v : Vertex}
    {o : Lattice.Octant} (hc : octantCube v o ∉ K)
    (hc₁ : SameRegion L.sheets (octantCube v o) (coarseCube M c₁))
    (hmixed : ¬SeesOneSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) v o)
    {t : L.squares} {o₁ : Lattice.Octant} {q : Plane} (ho : SameSector L.sheets v o o₁)
    (ht : (t : Square) = octantFace v o₁ q) {n : ℕ}
    (hrank : ∀ o' p, SameSector L.sheets v o o' → ∀ x : L.squares,
      (x : Square) = octantFace v o' p → (L.neg x == o'.side p) = (L.neg t == o₁.side q) →
        n ≤ (L.refined M).splitRank slab above c₁ (octantFace (scaled M v) o' p)) :
    ∃ g t' : (L.refined M).squares, (t' : Square) = octantFace (scaled M v) o₁ q ∧
      n ≤ (L.refined M).splitRank slab above c₁ g ∧
      ((∃ u w, curveChain (refinedCurve M S next) (refinedNext M h.curve) u w ≠ 0 ∧
          (L.refined M).edgeValue g u w ≠ 0) ∨
        ∃ x : (L.refined M).squares, ∃ s ∈ L.squares, ∃ r ∈ L.squares, r ≠ s ∧
          IsSubsquare M s g ∧ IsSubsquare M r x ∧
          (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) x g ∧
          ¬(L.refined M).Faces c₁ x) ∧
      ReflTransGen (fun a b : (L.refined M).squares =>
        n ≤ (L.refined M).splitRank slab above c₁ b ∧
          ((∃ s ∈ L.squares, IsNextSubsquare M s a b) ∨
            ∃ s r, s ≠ r ∧ IsSubsquare M s a ∧ IsSubsquare M r b ∧
              (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) a b)) g t' := by
  have hmem : ∀ (x : L.squares) o' p, (x : Square) = octantFace v o' p →
      octantFace (scaled M v) o' p ∈ (L.refined M).squares := fun x o' p hx =>
    (mem_refined hM _).2 ⟨x, x.2, by rw [hx]; exact (isSubsquare_corner_iff hM v o' p _).2 rfl⟩
  have hcorner : ∀ (x : L.squares) o' p, (x : Square) = octantFace v o' p →
      IsSubsquare M x (octantFace (scaled M v) o' p) := fun x o' p hx => by
    rw [hx]; exact (isSubsquare_corner_iff hM v o' p _).2 rfl
  have hne : ∀ {a b : L.squares}, (Layout.PassesAt L) S next v a b → (a : Square) ≠ b := fun hab e => by
    obtain ⟨w, -, hne, hopp, -⟩ := hab
    rw [Subtype.ext e] at hne hopp
    omega
  obtain ⟨g, hg, hgs, hpath⟩ := (IsSampledAt.exists_fan h) hc hmixed ho ht
  obtain ⟨og, pg, hsg, hgf, hgb⟩ := hgs
  suffices hwalk : ∀ b, ReflTransGen (fun a b => (Layout.PassesAt L) S next v a b ∧
      (Layout.ShowsAt L) v o (L.neg t == o₁.side q) b) g b → ∀ ob pb, (b : Square) = octantFace v ob pb →
      ∃ b' : (L.refined M).squares, (b' : Square) = octantFace (scaled M v) ob pb ∧
        ReflTransGen (fun a b : (L.refined M).squares =>
          n ≤ (L.refined M).splitRank slab above c₁ b ∧
            ((∃ s ∈ L.squares, IsNextSubsquare M s a b) ∨
              ∃ s r, s ≠ r ∧ IsSubsquare M s a ∧ IsSubsquare M r b ∧
                (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) a b))
          ⟨_, hmem g og pg hgf⟩ b' by
    obtain ⟨t', ht', hp⟩ := hwalk t hpath o₁ q ht
    refine ⟨⟨_, hmem g og pg hgf⟩, t', ht', hrank og pg hsg g hgf hgb, ?_, hp⟩
    rcases hg with ⟨w, hw, hgw⟩ | ⟨x, hxg, hoff⟩
    · obtain ⟨r, -, rfl⟩ := FloerLinks.Detection.exists_axis_of_boundary_ne_zero
        (o := og) (p := pg) (v := v) (w := w) (by rw [← hgf]; exact right_ne_zero_of_mul hgw)
      refine .inl ⟨scaled M v, edgeEnd (scaled M v) og r, ?_,
        (edgeValue_corner hM hgf rfl og r).trans_ne hgw⟩
      rwa [FloerLinks.Detection.curveChain_refined_of_piece h.curve
        (isPiece_edgeEnd hM v og r)]
    · obtain ⟨w, -, hxw, -⟩ := id hxg
      obtain ⟨ox, hox, -, -⟩ := FloerLinks.exists_octantFace_eq
        (FloerLinks.Detection.mem_squareVertices.1
          (FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero
            (right_ne_zero_of_mul hxw))) true
      refine .inr ⟨⟨_, hmem x ox _ hox.symm⟩, g, g.2, x, x.2, hne hxg, hcorner g og pg hgf,
        hcorner x ox _ hox.symm, (PassesAt.corner (hab := hxg)) hM h.curve hox.symm hgf rfl rfl, ?_⟩
      rintro ⟨up, hup⟩
      refine hoff ⟨up, ?_⟩
      rw [← (hcorner x ox _ hox.symm).coarseCube_cubeOn hM]
      exact hc₁.trans ((sameRegion_refined_iff hM).1 hup)
  intro b hb
  induction hb with
  | refl =>
    intro ob pb hbf
    refine ⟨⟨_, hmem g og pg hgf⟩, ?_, .refl⟩
    have e := hgf.symm.trans hbf
    obtain rfl : pg = pb := by simpa [plane_octantFace] using congrArg Square.plane e
    rcases FloerLinks.Detection.eq_or_eq_flip_of_octantFace_eq e with rfl | rfl
    · rfl
    · exact (octantFace_flip ..).symm
  | @tail a b _ hab ih =>
    intro ob pb hbf
    obtain ⟨hab, ob', pb', hsb, hbf', hbb⟩ := hab
    obtain ⟨oa, hoa, -, -⟩ := FloerLinks.exists_octantFace_eq (by
      obtain ⟨w, -, haw, -⟩ := hab
      exact FloerLinks.Detection.mem_squareVertices.1
        (FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero
          (right_ne_zero_of_mul haw))) true
    obtain ⟨a', ha', hp⟩ := ih oa _ hoa.symm
    refine ⟨⟨_, hmem b ob pb hbf⟩, rfl, hp.tail ⟨?_, .inr ⟨a, b, hne hab, ?_, ?_, ?_⟩⟩⟩
    · have e := hbf.symm.trans hbf'
      obtain rfl : pb = pb' := by simpa [plane_octantFace] using congrArg Square.plane e
      have := hrank ob' pb hsb b hbf' hbb
      rcases FloerLinks.Detection.eq_or_eq_flip_of_octantFace_eq e with rfl | rfl
      · exact this
      · simpa only [octantFace_flip] using this
    · rw [ha']; exact hcorner a oa _ hoa.symm
    · exact hcorner b ob pb hbf
    · exact (PassesAt.corner (hab := hab)) hM h.curve hoa.symm hbf ha' rfl

end Layout

end FurtherTheory.GrigsbyNi
