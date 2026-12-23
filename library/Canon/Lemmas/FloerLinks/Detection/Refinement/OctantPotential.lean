/-
Lemmas only: potentials on the octants at a vertex of acute sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorPotential

/-!
# Potentials at a vertex from potentials round its edges

A function on the squares at a vertex of acute sheets that is a coboundary round each of the six
edges there is closed off the sheets, so it has a potential on each sector
(`FloerLinks.Lattice.exists_groundedPotential`).  One potential for each sector gives a
potential at the vertex.

## Main results

* `FloerLinks.Lattice.exists_octantPotential`: the potential at the vertex.
-/

open Grid.Cubical Relation

namespace FloerLinks.Lattice

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {a : Square → ℚ}

/-- The potential `g` has the change `a` across the face of the octant, or the value `a` on its
negative side if it is a sheet. -/
def SolvesAt (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (a : Square → ℚ)
    (g : Octant → ℚ) (o : Octant) (p : Plane) : Prop :=
  (¬IsExposed sheets v o p → o.side p = true →
      a (octantFace v o p) = g o - g (o.flip p)) ∧
    (IsExposed sheets v o p → neg (octantFace v o p) = o.side p →
      a (octantFace v o p) = g o)

/-- Flipping two axes in either order. -/
theorem Octant.flip_flip_comm (o : Octant) (p q : Plane) :
    (o.flip p).flip q = (o.flip q).flip p := by
  cases p <;> cases q <;> rfl

/-- A solution has the change of the function across no sheet. -/
theorem SolvesAt.sub_eq {g : Octant → ℚ} {o : Octant} {p : Plane} (hp : ¬IsExposed sheets v o p)
    (h : SolvesAt sheets neg v a g o p) (h' : SolvesAt sheets neg v a g (o.flip p) p) :
    faceChange a v o p = g (o.flip p) - g o := by
  unfold faceChange
  cases hs : o.side p
  · have := h'.1 (fun he => hp (isExposed_flip_iff.1 he)) (by simp [hs])
    rw [octantFace_flip, Octant.flip_flip] at this
    simp [this]
  · simp [h.1 hp hs]

/-- **The potential at a vertex.** -/
theorem exists_octantPotential (hac : IsAcuteAt sheets v) (hconn : IsNegConnectedAt sheets neg v)
    (hedge : ∀ (o : Octant) r, ∃ f : Octant → ℚ, ∀ o', o'.side r = o.side r → ∀ p, p ≠ r →
      SolvesAt sheets neg v a f o' p) :
    ∃ g : Octant → ℚ, ∀ o p, SolvesAt sheets neg v a g o p := by
  have hclosed : IsClosedAt sheets a v := fun o q r hqr h₁ h₂ h₃ h₄ => by
    obtain ⟨t, htq, htr⟩ : ∃ t, t ≠ q ∧ t ≠ r := by
      cases q <;> cases r <;>
        first | exact absurd rfl hqr | exact ⟨.xy, by decide, by decide⟩ |
          exact ⟨.xz, by decide, by decide⟩ | exact ⟨.yz, by decide, by decide⟩
    obtain ⟨f, hf⟩ := hedge o t
    have hside : ∀ (c : Octant) {s}, t ≠ s → c.side t = o.side t → (c.flip s).side t = o.side t :=
      fun c s hts hc => (c.side_flip_of_ne hts).trans hc
    have step : ∀ (c : Octant) {s}, ¬IsExposed sheets v c s → c.side t = o.side t → t ≠ s →
        faceChange a v c s = f (c.flip s) - f c := fun c s hc hct hts =>
      (hf c hct s hts.symm).sub_eq hc (hf _ (hside c hts hct) s hts.symm)
    rw [step o h₁ rfl htq, step _ h₂ (hside o htq rfl) htr, step o h₃ rfl htr,
      step _ h₄ (hside o htr rfl) htq, Octant.flip_flip_comm o r q]
    ring
  have hgrounded : ∀ o, ∃ u, IsSectorPotential sheets neg a v o u := fun o =>
    exists_groundedPotential hac hclosed hconn fun c r _ _ => by
      obtain ⟨f, hf⟩ := hedge c r
      exact ⟨f, fun x q hx hq => ⟨fun he => (hf x hx q hq).sub_eq he
        (hf _ ((x.side_flip_of_ne hq.symm).trans hx) q hq), fun he => (hf x hx q hq).2 he.1 he.2⟩⟩
  choose u hu using hgrounded
  -- one octant of each sector
  classical
  let rep : Octant → Octant := fun o => Classical.epsilon (SameSector sheets v o)
  have hrep : ∀ o, SameSector sheets v (rep o) o := fun o =>
    (Classical.epsilon_spec (p := SameSector sheets v o) ⟨o, .refl⟩).symm
  refine ⟨fun o => u (rep o) o, fun o p => ⟨fun hp hside => ?_, fun he hn => ?_⟩⟩
  · have e : rep (o.flip p) = rep o := congrArg Classical.epsilon (funext fun x => propext
      ⟨fun h => (SameSector.flip hp).trans h, fun h => (SameSector.flip hp).symm.trans h⟩)
    have h := (hu (rep o) o p (hrep o)).1 hp
    rw [faceChange, if_pos hside] at h
    show _ = u (rep o) o - u (rep (o.flip p)) (o.flip p)
    rw [e]
    linarith
  · exact (hu (rep o) o p (hrep o)).2 ⟨he, hn⟩

end FloerLinks.Lattice
