/-
Linking colourings of Kirby diagrams in a group, an invariant of front boundary equivalence.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Kirby.LinkingColouring.Deformation

/-!
# Linking colourings and front boundaries

A circle around strands colours like a dotted unknot and a separate framed unknot does not matter,
so the colourings of a diagram depend only on its front boundary.
-/

namespace Kirby.KirbyDiagram

variable {G : Type*} [Group G]

/-- A circle around strands colours like a dotted unknot. -/
theorem colours_meridianCircle (n : ℕ) (X Y : List (Colour G)) :
    colours (meridianCircle n) X Y ↔ colours (ring n) X Y := by
  unfold meridianCircle
  constructor
  · rintro ⟨Z, ⟨W, h₁, h₂⟩, h₃⟩
    rw [colours_comp_strands, colours_strands_comp] at h₁
    rw [colours_comp_strands] at h₂ h₃
    obtain ⟨A, P, A', P', rfl, rfl, ⟨rfl, c, rfl⟩, rfl, hP⟩ := h₁
    obtain ⟨L, M, L', M', e, rfl, ⟨rfl, hL⟩, V, ⟨u, v, hu, hv, rfl, rfl⟩,
      u', v', hu', hv', e', rfl⟩ := h₂
    obtain ⟨C, Q, C', Q', e'', rfl, ⟨rfl, c', rfl⟩, rfl, hQ⟩ := h₃
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hL
    obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 hv'
    obtain ⟨rfl, e₂⟩ := List.append_inj' e' rfl
    obtain rfl : u₀ = v₁ := by simpa using e₂
    simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq] at e e''
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, e₀, rfl⟩ := e''
    have e₁ : charge (raise (charge [bar c]) P) = 1 := shift_eq_self.1 e₀
    exact ⟨by simpa using hP, by simpa using e₁, charge [bar c], rfl⟩
  · rintro ⟨hX, hq, d, rfl⟩
    let c : Colour G := (d⁻¹, 1)
    exact ⟨[c] ++ ([bar c] ++ raise d X),
      ⟨[c, bar c] ++ X, (colours_comp_strands _ _ _ _).2 ((colours_strands_comp _ _ _ _).2
          ⟨[], X, _, X, rfl, rfl, ⟨rfl, _, rfl⟩, rfl, hX⟩),
        (colours_comp_strands _ _ _ _).2 ⟨[c], [bar c] ++ X, [c], _, rfl, rfl,
          ⟨rfl, rfl⟩, raise d X ++ [bar c], ⟨[bar c], X, rfl, hX, rfl, by simp [c, bar]⟩,
          raise d X, [bar c], by simp [hX], rfl, rfl, by simp [hq]⟩⟩,
      (colours_comp_strands _ _ _ _).2 ⟨[c, bar c], raise d X, [], raise d X, by simp, rfl,
        ⟨rfl, _, rfl⟩, rfl, by simp [hX]⟩⟩

/-- A separate unknot of framing one or minus one does not matter. -/
theorem colours_framedUnknot (s : Bool) (X Y : List (Colour G)) :
    colours (framedUnknot s) X Y ↔ colours (KirbyDiagram.id 0) X Y := by
  constructor
  · intro h
    obtain ⟨hX, hY⟩ := colours_length h
    exact ⟨(List.eq_nil_of_length_eq_zero hX).trans (List.eq_nil_of_length_eq_zero hY).symm, hX⟩
  · rintro ⟨rfl, h⟩
    obtain rfl := List.eq_nil_of_length_eq_zero h
    let c : Colour G := (1, 1)
    exact ⟨[c, bar c], ⟨[c, bar c], ⟨rfl, _, rfl⟩, [c], [bar c], [c], [bar c], rfl, rfl,
      (colours_bundleKink s 1 _ _).2 ⟨rfl, by cases s <;> simp [c]⟩, rfl, rfl⟩, rfl, _, rfl⟩

/-- Colourings are unchanged by front boundary equivalence. -/
theorem FrontBoundaryEquiv.colours_iff {a b : ℕ} {f g : KirbyDiagram a b}
    (h : FrontBoundaryEquiv f g) :
    ∀ X Y : List (Colour G), colours f X Y ↔ colours g X Y := by
  induction h with
  | deformation h => exact h.colours_iff
  | symm _ ih => exact fun X Y => (ih X Y).symm
  | trans _ _ ih ih' => exact fun X Y => (ih X Y).trans (ih' X Y)
  | comp_congr _ _ ih ih' =>
    exact fun X Y => exists_congr fun Z => and_congr (ih X Z) (ih' Z Y)
  | tensor_congr _ _ ih ih' =>
    exact fun X Y => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ih _ _) (ih' _ _)))
  | trade n => exact fun X Y => (colours_meridianCircle n X Y).symm
  | blowUp s => exact colours_framedUnknot s

end Kirby.KirbyDiagram
