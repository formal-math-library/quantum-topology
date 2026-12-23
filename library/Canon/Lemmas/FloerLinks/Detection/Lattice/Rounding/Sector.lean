/-
Lemmas only: sectors of acute sheets seen from the common vertices of their cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Acute

/-!
# Sectors and regions

Two octants of one acute sector are joined in it by steps on the axes on which they differ, so
whether two cubes are in one sector does not depend on the common vertex at which this is asked.
A set of cubes is a region when it is closed under the steps off the sheets; it then consists of
whole sectors at each vertex.

## Main results

* `FloerLinks.Lattice.inSector_iff`: independence of the vertex.
* `FloerLinks.Lattice.IsRegion.mem_iff_of_sameSector`: regions consist of sectors.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

/-- The coordinate of a vertex along the normal of a plane. -/
def normalCoord : Plane → Vertex → ℤ
  | .xy, v => v.z
  | .xz, v => v.y
  | .yz, v => v.x

/-- A vertex is given by its coordinates. -/
theorem ext_normalCoord {v w : Vertex} (h : ∀ q, normalCoord q v = normalCoord q w) : v = w :=
  Vertex.ext (h .yz) (h .xz) (h .xy)

/-- An octant is given by its sides. -/
theorem Octant.ext_side {o o' : Octant} (h : ∀ q, o.side q = o'.side q) : o = o' :=
  Prod.ext (h .yz) (Prod.ext (h .xz) (h .xy))

/-- The cube of an octant along each axis. -/
theorem normalCoord_octantCube (v : Vertex) (o : Octant) (q : Plane) :
    normalCoord q (octantCube v o) = normalCoord q v - if o.side q then 0 else 1 := by
  cases q <;> rfl

/-- Different octants have different cubes. -/
theorem octantCube_injective (v : Vertex) : Function.Injective (octantCube v) := fun o o' h =>
  Octant.ext_side fun q => by
    have e := congrArg (normalCoord q) h
    rw [normalCoord_octantCube, normalCoord_octantCube] at e
    cases ha : o.side q <;> cases hb : o'.side q <;> simp [ha, hb] at e ⊢ <;>
      omega

/-- A cube with a corner at `v` is the cube of an octant there. -/
theorem exists_eq_octantCube {c v : Vertex}
    (h : ∀ q, normalCoord q c = normalCoord q v ∨ normalCoord q c = normalCoord q v - 1) :
    ∃ o, c = octantCube v o := by
  refine ⟨(decide (c.x = v.x), decide (c.y = v.y), decide (c.z = v.z)), ext_normalCoord fun q => ?_⟩
  rw [normalCoord_octantCube]
  cases q
  · rcases h .xy with e | e <;> simp only [normalCoord] at e ⊢ <;> simp [Octant.side, e]
  · rcases h .xz with e | e <;> simp only [normalCoord] at e ⊢ <;> simp [Octant.side, e]
  · rcases h .yz with e | e <;> simp only [normalCoord] at e ⊢ <;> simp [Octant.side, e]

/-- The square between a cube and its neighbour does not depend on the vertex. -/
theorem octantFace_eq_of_cubes {v v' : Vertex} {o o' : Octant} {p : Plane}
    (h : octantCube v o = octantCube v' o')
    (h' : octantCube v (o.flip p) = octantCube v' (o'.flip p)) :
    octantFace v o p = octantFace v' o' p := by
  obtain ⟨a, b, c⟩ := o
  obtain ⟨a', b', c'⟩ := o'
  cases p <;> cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [octantCube, octantFace, Octant.flip, Vertex.ext_iff, Square.ext_iff] at h h' ⊢ <;>
    omega

variable {sheets : Set Square} {v v' : Vertex} {o o' : Octant}

/-- **Sectors are box-connected.** A property that holds of an octant and passes along steps off
the sheets on the axes on which it and the target differ holds of the target in its sector. -/
theorem IsAcuteAt.induction_toward (h : IsAcuteAt sheets v) (hs : SameSector sheets v o o')
    {P : Octant → Octant → Prop} (hrefl : ∀ a, P a a)
    (hhead : ∀ a b p, ¬IsExposed sheets v a p → a.side p ≠ b.side p →
      P (a.flip p) b → P a b)
    (hlast : ∀ a b p, ¬IsExposed sheets v b p → a.side p ≠ b.side p →
      P a (b.flip p) → P a b) :
    P o o' := by
  classical
  suffices key : ∀ (k : ℕ) (a b : Octant),
      (if a.1 = b.1 then 0 else 1) + (if a.2.1 = b.2.1 then 0 else 1) +
        (if a.2.2 = b.2.2 then 0 else 1) = k →
      SameSector sheets v a b → P a b from key _ o o' rfl hs
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b hk hab
    by_cases he : ∀ q, a.side q = b.side q
    · exact Octant.ext_side he ▸ hrefl a
    push Not at he
    obtain ⟨p, hp⟩ := he
    have hlt : ∀ a' b' : Octant, a'.side p = b'.side p →
        (∀ q, q ≠ p → a'.side q = a.side q ∧ b'.side q = b.side q) →
        (if a'.1 = b'.1 then 0 else 1) + (if a'.2.1 = b'.2.1 then 0 else 1) +
          (if a'.2.2 = b'.2.2 then 0 else 1) < k := by
      intro a' b' e hq
      subst hk
      cases p
      · obtain ⟨h₁, h₂⟩ := hq .yz (by decide)
        obtain ⟨h₃, h₄⟩ := hq .xz (by decide)
        simp only [Octant.side] at e hp h₁ h₂ h₃ h₄
        simp [e, hp, h₁, h₂, h₃, h₄]
      · obtain ⟨h₁, h₂⟩ := hq .yz (by decide)
        obtain ⟨h₃, h₄⟩ := hq .xy (by decide)
        simp only [Octant.side] at e hp h₁ h₂ h₃ h₄
        simp [e, hp, h₁, h₂, h₃, h₄]
      · obtain ⟨h₁, h₂⟩ := hq .xz (by decide)
        obtain ⟨h₃, h₄⟩ := hq .xy (by decide)
        simp only [Octant.side] at e hp h₁ h₂ h₃ h₄
        simp [e, hp, h₁, h₂, h₃, h₄]
    by_cases hea : IsExposed sheets v a p
    · have heb : ¬IsExposed sheets v b p := fun heb => hp (h a b p hab hea heb)
      refine hlast a b p heb hp (ih _ (hlt a (b.flip p) ?_ fun q hq =>
        ⟨rfl, b.side_flip_of_ne hq⟩) a (b.flip p) rfl (hab.trans (SameSector.flip heb)))
      rw [Octant.side_flip_self]
      cases ha : a.side p <;> cases hb : b.side p <;> simp [ha, hb] at hp ⊢
    · refine hhead a b p hea hp (ih _ (hlt (a.flip p) b ?_ fun q hq =>
        ⟨a.side_flip_of_ne hq, rfl⟩) (a.flip p) b rfl ((SameSector.flip hea).symm.trans hab))
      rw [Octant.side_flip_self]
      cases ha : a.side p <;> cases hb : b.side p <;> simp [ha, hb] at hp ⊢

/-- Two cubes are in one sector at some vertex of both. -/
def InSector (sheets : Set Square) (c c' : Vertex) : Prop :=
  ∃ v o o', octantCube v o = c ∧ octantCube v o' = c' ∧ SameSector sheets v o o'

/-- **Being in one sector does not depend on the vertex.** -/
theorem sameSector_of_octantCube_eq (h : IsAcuteAt sheets v) (hs : SameSector sheets v o o')
    {u u' : Octant} (e : octantCube v o = octantCube v' u)
    (e' : octantCube v o' = octantCube v' u') : SameSector sheets v' u u' := by
  refine h.induction_toward hs (P := fun a b => ∀ u u', octantCube v a = octantCube v' u →
    octantCube v b = octantCube v' u' → SameSector sheets v' u u')
    (fun a u u' e e' => octantCube_injective v' (e.symm.trans e') ▸ .refl) ?_ ?_ u u' e e'
  · intro a b p hp hne ih u u' e e'
    obtain ⟨hflip, hface⟩ := flip_eq hne e e'
    exact (SameSector.flip (show ¬IsExposed sheets v' u p by
      simpa only [IsExposed, ← hface] using hp)).trans (ih _ _ hflip e')
  · intro a b p hp hne ih u u' e e'
    obtain ⟨hflip, hface⟩ := flip_eq hne.symm e' e
    exact (ih _ _ e hflip).trans (SameSector.flip (show ¬IsExposed sheets v' u' p by
      simpa only [IsExposed, ← hface] using hp)).symm
where
  flip_eq {a b u u' : Octant} {p : Plane} (hne : a.side p ≠ b.side p)
      (e : octantCube v a = octantCube v' u) (e' : octantCube v b = octantCube v' u') :
      octantCube v (a.flip p) = octantCube v' (u.flip p) ∧
        octantFace v a p = octantFace v' u p := by
    have hflip : octantCube v (a.flip p) = octantCube v' (u.flip p) := by
      refine ext_normalCoord fun q => ?_
      have e₁ := congrArg (normalCoord q) e
      have e₂ := congrArg (normalCoord q) e'
      simp only [normalCoord_octantCube] at e₁ e₂ ⊢
      by_cases hq : q = p
      · subst hq
        simp only [Octant.side_flip_self]
        cases ha : a.side q <;> cases hb : b.side q <;> cases hu : u.side q <;>
          cases hu' : u'.side q <;> simp [ha, hb, hu, hu'] at hne e₁ e₂ ⊢ <;> omega
      · rw [Octant.side_flip_of_ne _ hq, Octant.side_flip_of_ne _ hq]
        exact e₁
    exact ⟨hflip, octantFace_eq_of_cubes e hflip⟩

/-- Being in one sector, asked at a given common vertex. -/
theorem inSector_iff (h : ∀ w, IsAcuteAt sheets w) :
    InSector sheets (octantCube v o) (octantCube v o') ↔ SameSector sheets v o o' :=
  ⟨fun ⟨_, _, _, e, e', hs⟩ => sameSector_of_octantCube_eq (h _) hs e e',
    fun hs => ⟨v, o, o', rfl, rfl, hs⟩⟩

/-- A set of cubes is a region when it is closed under steps off the sheets. -/
def IsRegion (sheets : Set Square) (R : Set Vertex) : Prop :=
  ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R)

/-- A region consists of whole sectors. -/
theorem IsRegion.mem_iff_of_sameSector {R : Set Vertex} (hR : IsRegion sheets R)
    (hs : SameSector sheets v o o') : octantCube v o ∈ R ↔ octantCube v o' ∈ R := by
  induction hs with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨p, hp, rfl⟩ := hab
    refine ih.trans ?_
    have e₁ := cubeOn_octantFace v a p
    have e₂ := cubeOn_octantFace v (a.flip p) p
    rw [octantFace_flip, Octant.side_flip_self] at e₂
    rw [← e₁, ← e₂]
    cases a.side p
    exacts [(hR _ hp).symm, hR _ hp]

end FloerLinks.Lattice
