/-
Lemmas only: negative faces of the sectors after a split.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorBody
import Canon.Lemmas.FloerLinks.Detection.Lattice.TameSplit

/-!
# Negative faces after a split

After a tame split each sector is a colour class of an old one.  Its negative faces are chained by
common edges in four cases: all faces of the
sector have one sign; every octant has a negative face on one axis; the sector lies on one side of
a sheet whose signs do not change along one axis, the other faces having one sign; or the sector
is a layer of an old one whose sheets do not change along the axis of the layers, the new faces
being positive.

## Main results

* `FloerLinks.Lattice.isNegConnectedFrom_of_capped`: a negative face in every octant.
* `FloerLinks.Lattice.isNegConnectedFrom_of_flat`: one side of a flat sheet.
* `FloerLinks.Lattice.isNegConnectedFrom_of_layer`: a layer of an old sector.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {sheets sheets' : Set Square} {neg : Square → Bool} {v : Vertex} {o a b : Octant}
  {p q r z : Plane}

/-- The negative faces of the sector of one octant are chained by common edges. -/
def IsNegConnectedFrom (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant) :
    Prop :=
  ∀ a b p q, SameSector sheets v o a → SameSector sheets v o b → IsNegFace sheets neg v a p →
    IsNegFace sheets neg v b q →
      Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (a, p) (b, q)

/-- The negative faces are chained at a vertex as soon as they are in each sector. -/
theorem isNegConnectedAt_of_forall (h : ∀ o, IsNegConnectedFrom sheets neg v o) :
    IsNegConnectedAt sheets neg v :=
  fun o o' p p' hs hp hp' => h o o o' p p' .refl hs hp hp'

/-- A third plane, different from two given ones. -/
theorem exists_plane_ne (p q : Plane) : ∃ r : Plane, p ≠ r ∧ q ≠ r := by
  cases p <;> cases q <;>
    first
      | exact ⟨.xy, by decide, by decide⟩
      | exact ⟨.xz, by decide, by decide⟩
      | exact ⟨.yz, by decide, by decide⟩

/-- Three different planes are all the planes. -/
theorem plane_cases {x y : Plane} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) (s : Plane) :
    s = x ∨ s = y ∨ s = z := by
  cases x <;> cases y <;> first | exact absurd rfl h₁ | cases z <;>
    first | exact absurd rfl h₂ | exact absurd rfl h₃ | cases s <;> simp

/-- An octant on the side of `a` along `x` is `a` or its reflection in `y`, in `z`, or in both. -/
theorem eq_or_eq_flip_of_side_eq {c : Octant} {x y : Plane} (h₁ : x ≠ y) (h₂ : x ≠ z)
    (h₃ : y ≠ z) (hc : c.side x = a.side x) :
    c = a ∨ c = a.flip y ∨ c = a.flip z ∨ c = (a.flip z).flip y := by
  have key : ∀ d : Octant, d.side x = a.side x → c.side y = d.side y → c.side z = d.side z →
      c = d := fun d h₀ hy hz => Octant.ext_side fun s => by
    rcases plane_cases h₁ h₂ h₃ s with rfl | rfl | rfl
    exacts [hc.trans h₀.symm, hy, hz]
  by_cases hcy : c.side y = a.side y <;> by_cases hcz : c.side z = a.side z
  · exact .inl (key a rfl hcy hcz)
  · refine .inr (.inr (.inl (key _ (a.side_flip_of_ne h₂) (hcy.trans (a.side_flip_of_ne h₃).symm)
      ?_)))
    rw [Octant.side_flip_self]
    exact Bool.eq_not_of_ne hcz
  · refine .inr (.inl (key _ (a.side_flip_of_ne h₁) ?_
      (hcz.trans (a.side_flip_of_ne h₃.symm).symm)))
    rw [Octant.side_flip_self]
    exact Bool.eq_not_of_ne hcy
  · refine .inr (.inr (.inr (key _ (((a.flip z).side_flip_of_ne h₁).trans
      (a.side_flip_of_ne h₂)) ?_ ?_)))
    · rw [Octant.side_flip_self, a.side_flip_of_ne h₃]
      exact Bool.eq_not_of_ne hcy
    · rw [(a.flip z).side_flip_of_ne h₃.symm, Octant.side_flip_self]
      exact Bool.eq_not_of_ne hcz

/-- **A negative face in every octant of the sector.** -/
theorem isNegConnectedFrom_of_capped (ha : IsAcuteAt sheets v)
    (hcap : ∀ a, SameSector sheets v o a → IsNegFace sheets neg v a r) :
    IsNegConnectedFrom sheets neg v o := by
  intro a b p q has hbs hap hbq
  have path : ∀ {c}, SameSector sheets v a c →
      Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (a, r) (c, r) := by
    intro c hc
    induction hc with
    | refl => exact .refl
    | @tail c d hac hcd ih =>
      obtain ⟨s, hs, rfl⟩ := hcd
      obtain ⟨e, hre, hse⟩ := exists_plane_ne r s
      exact ih.tail (ha.edgeJoinedAt (SameSector.flip hs)
        (hcap _ ((has.trans hac).trans (SameSector.flip hs))) hre hre
        (c.side_flip_of_ne hse.symm).symm)
  exact ((Relation.ReflTransGen.single (ha.edgeJoinedAt_self (hcap a has) p)).trans
    (path (has.symm.trans hbs))).tail (ha.edgeJoinedAt_self hbq r)

/-- **One sign in the sector.** -/
theorem isNegConnectedFrom_of_uniform (ha : IsAcuteAt sheets v)
    (hsign : ∀ a b p q, SameSector sheets v o a → SameSector sheets v o b →
      IsNegFace sheets neg v a p → IsExposed sheets v b q → IsNegFace sheets neg v b q) :
    IsNegConnectedFrom sheets neg v o :=
  fun _ _ _ _ h h' hn hn' => ha.reflTransGen_edgeJoinedAt (h.symm.trans h') hn hn'
    fun a b p q hc hd _ hde hcn => hsign a b p q (h.trans hc) (h.trans hd) hcn hde

/-- Steps round an edge stay in the sector and on the side of the edge. -/
theorem sameSector_of_isEdgeStep (h : Relation.ReflTransGen (IsEdgeStep sheets v r) a b) :
    SameSector sheets v a b ∧ b.side r = a.side r := by
  induction h with
  | refl => exact ⟨.refl, rfl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨s, hsr, hs, rfl⟩ := hcd
    exact ⟨ih.1.trans (SameSector.flip hs), (c.side_flip_of_ne hsr.symm).trans ih.2⟩

/-- **One side of a flat sheet.**  The octants of the sector all reach the sheet normal to `p₀`,
its sign there does not change along the axis `z`, and the other faces have one sign. -/
theorem isNegConnectedFrom_of_flat {p₀ y : Plane} (ha : IsAcuteAt sheets v) (hzp : z ≠ p₀)
    (hyp : y ≠ p₀) (hyz : y ≠ z)
    (hcap : ∀ a, SameSector sheets v o a → IsExposed sheets v a p₀)
    (hinv : ∀ a, SameSector sheets v o a → SameSector sheets v o (a.flip z) →
      IsNegFace sheets neg v a p₀ → IsNegFace sheets neg v (a.flip z) p₀)
    (hother : ∀ a b p q, SameSector sheets v o a → SameSector sheets v o b → p ≠ p₀ → q ≠ p₀ →
      IsNegFace sheets neg v a p → IsExposed sheets v b q → IsNegFace sheets neg v b q) :
    IsNegConnectedFrom sheets neg v o := by
  have hside : ∀ a b, SameSector sheets v o a → SameSector sheets v o b →
      a.side p₀ = b.side p₀ :=
    fun a b h h' => ha a b p₀ (h.symm.trans h') (hcap a h) (hcap b h')
  -- two of the faces off `p₀` are joined round the edge along its axis
  have hnew : ∀ {a b p q}, SameSector sheets v o a → SameSector sheets v o b → p ≠ p₀ → q ≠ p₀ →
      IsNegFace sheets neg v b q → EdgeJoinedAt sheets neg v (a, p) (b, q) :=
    fun {a b p q} h h' hp hq hn => ha.edgeJoinedAt (h.symm.trans h') hn hp hq (hside a b h h')
  -- two faces on `p₀` are chained
  have hold : ∀ {a b}, SameSector sheets v o a → SameSector sheets v o b →
      IsNegFace sheets neg v a p₀ → IsNegFace sheets neg v b p₀ →
      Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (a, p₀) (b, p₀) := by
    intro a b h h' hn hn'
    by_cases hy : a.side y = b.side y
    · exact .single (ha.edgeJoinedAt (h.symm.trans h') hn' hyp.symm hyp.symm hy)
    by_cases hz : a.side z = b.side z
    · exact .single (ha.edgeJoinedAt (h.symm.trans h') hn' hzp.symm hzp.symm hz)
    obtain ⟨t, ht⟩ := ha.exists_side o z
    by_cases hat : a.side z = t
    · have hb := h'.trans (SameSector.flip (ht b h' fun e => hz (hat.trans e.symm)))
      refine (Relation.ReflTransGen.single (ha.edgeJoinedAt (h.symm.trans hb) (hinv b h' hb hn')
        hzp.symm hzp.symm ?_)).tail (ha.edgeJoinedAt ((SameSector.symm hb).trans h') hn' hyp.symm
          hyp.symm (b.side_flip_of_ne hyz))
      rw [Octant.side_flip_self]
      exact Bool.eq_not_of_ne hz
    · have ha' := h.trans (SameSector.flip (ht a h hat))
      refine (Relation.ReflTransGen.single (ha.edgeJoinedAt (h.symm.trans ha') (hinv a h ha' hn)
        hyp.symm hyp.symm (a.side_flip_of_ne hyz).symm)).tail
          (ha.edgeJoinedAt ((SameSector.symm ha').trans h') hn' hzp.symm hzp.symm ?_)
      rw [Octant.side_flip_self]
      exact (Bool.eq_not_of_ne (Ne.symm hz)).symm
  -- a face on `p₀` is chained to one off it
  have hmixed : ∀ {a b q}, SameSector sheets v o a → SameSector sheets v o b → q ≠ p₀ →
      IsNegFace sheets neg v a p₀ → IsNegFace sheets neg v b q →
      ∃ c s, SameSector sheets v o c ∧ s ≠ p₀ ∧ IsNegFace sheets neg v c s ∧
        IsNegFace sheets neg v c p₀ := by
    intro a b q h h' hq hn hn'
    by_cases hay : IsExposed sheets v a y
    · exact ⟨a, y, h, hyp, hother b a q y h' h hq hyp hn' hay, hn⟩
    by_cases haz : IsExposed sheets v a z
    · exact ⟨a, z, h, hzp, hother b a q z h' h hq hzp hn' haz, hn⟩
    have hz' := h.trans (SameSector.flip haz)
    have hy' := h.trans (SameSector.flip hay)
    refine ⟨a.flip z, y, hz', hyp, hother b _ q y h' hz' hq hyp hn' ?_, hinv a h hz' hn⟩
    by_contra hzy
    -- all four octants on this side of the sheet are in the sector
    have hyz' := hz'.trans (SameSector.flip hzy)
    have hbne := hside a b h h'
    have all4 : ∀ c : Octant, c.side p₀ = a.side p₀ → SameSector sheets v o c := fun c hc => by
      rcases eq_or_eq_flip_of_side_eq hyp.symm hzp.symm hyz hc with rfl | rfl | rfl | rfl
      exacts [h, hy', hz', hyz']
    have hflip := all4 (b.flip q) ((b.side_flip_of_ne hq.symm).trans hbne.symm)
    exact (ha.sameSector_flip_iff.1 (h'.symm.trans hflip)) hn'.1
  intro a b p q h h' hn hn'
  by_cases hp : p = p₀ <;> by_cases hq : q = p₀
  · subst hp hq
    exact hold h h' hn hn'
  · subst hp
    obtain ⟨c, s, hc, hs, hcs, hcp⟩ := hmixed h h' hq hn hn'
    exact ((hold h hc hn hcp).tail (ha.edgeJoinedAt_self hcs p)).tail (hnew hc h' hs hq hn')
  · subst hq
    obtain ⟨c, s, hc, hs, hcs, hcp⟩ := hmixed h' h hp hn' hn
    exact ((Relation.ReflTransGen.single (hnew h hc hp hs hcs)).tail
      (ha.edgeJoinedAt_self hcp s)).trans (hold hc h' hcp hn')
  · exact .single (hnew h h' hp hq hn')

/-- **A layer of an old sector.**  The old sheets and their signs do not change along the axis
`r`, the new sector is the half of the old one on the side of `o`, and its negative faces are old
ones. -/
theorem isNegConnectedFrom_of_layer (ha' : IsAcuteAt sheets' v)
    (hold : IsNegConnectedFrom sheets neg v o)
    (hexp : ∀ a, SameSector sheets v o a → ¬IsExposed sheets v a r)
    (hinv : ∀ a p, SameSector sheets v o a → IsNegFace sheets neg v a p →
      IsNegFace sheets neg v (a.flip r) p)
    (hlayer : ∀ a, SameSector sheets' v o a ↔ SameSector sheets v o a ∧ a.side r = o.side r)
    (hneg : ∀ a p, SameSector sheets' v o a →
      (IsNegFace sheets' neg v a p ↔ IsNegFace sheets neg v a p)) :
    IsNegConnectedFrom sheets' neg v o := by
  intro a b p q h h' hn hn'
  -- the projection of an octant of the old sector to the layer
  let proj : Octant → Octant := fun c => if c.side r = o.side r then c else c.flip r
  have hproj : ∀ c, SameSector sheets v o c → SameSector sheets' v o (proj c) := fun c hc => by
    simp only [proj]
    split_ifs with e
    · exact (hlayer c).2 ⟨hc, e⟩
    · refine (hlayer _).2 ⟨hc.trans (SameSector.flip (hexp c hc)), ?_⟩
      rw [Octant.side_flip_self]
      cases h₁ : c.side r <;> cases h₂ : o.side r <;> simp_all
  have hfix : ∀ c, SameSector sheets' v o c → proj c = c := fun c hc =>
    if_pos ((hlayer c).1 hc).2
  have hprojneg : ∀ c s, SameSector sheets v o c → IsNegFace sheets neg v c s →
      IsNegFace sheets' neg v (proj c) s := fun c s hc hn => by
    refine (hneg _ s (hproj c hc)).2 ?_
    simp only [proj]
    split_ifs
    exacts [hn, hinv c s hc hn]
  have key : ∀ {x}, Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (a, p) x →
      SameSector sheets v o x.1 ∧
        Relation.ReflTransGen (EdgeJoinedAt sheets' neg v) (a, p) (proj x.1, x.2) := by
    intro x hx
    induction hx with
    | refl => exact ⟨((hlayer a).1 h).1, by rw [hfix a h]⟩
    | @tail x y _ hxy ih =>
      obtain ⟨hy, e, hxe, hye, hsteps⟩ := hxy
      obtain ⟨hxy', hside⟩ := sameSector_of_isEdgeStep hsteps
      have hys := ih.1.trans hxy'
      refine ⟨hys, ih.2.tail (ha'.edgeJoinedAt ((hproj _ ih.1).symm.trans (hproj _ hys))
        (hprojneg _ _ hys hy) hxe hye ?_)⟩
      by_cases her : e = r
      · subst her
        exact ((hlayer _).1 (hproj _ ih.1)).2.trans ((hlayer _).1 (hproj _ hys)).2.symm
      · simp only [proj]
        split_ifs <;> simp only [Octant.side_flip_of_ne _ her, hside]
  obtain ⟨-, hchain⟩ := key (hold a b p q ((hlayer a).1 h).1 ((hlayer b).1 h').1
    ((hneg a p h).1 hn) ((hneg b q h').1 hn'))
  rwa [hfix b h'] at hchain

end FloerLinks.Lattice
