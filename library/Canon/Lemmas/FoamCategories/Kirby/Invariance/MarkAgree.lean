/-
Markings that differ by one step of a mark agree.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkAway
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkCups
import Canon.Lemmas.FoamCategories.Kirby.Invariance.EssentialAnnuli

/-!
# A mark moved by one segment keeps agreement

The shift of the moved mark carries dots and the annuli of other components up to units, and
cups and caps of the moved component up to scalars, which are units as annuli are essential.

## Main results

* `FoamCat.TangleMarking.IsMarkTurn.agree`: the agreement.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A square of multiples. -/
theorem exists_smul_of_units {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y X' Y' : C} {i : X ⟶ X'} {j : Y ⟶ Y'} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : ∃ c : kˣ, f = (c : k) • g) (hf' : ∃ c : kˣ, f' = (c : k) • g')
    (h : ∃ x : k, g ≫ j = x • (i ≫ g')) : ∃ x : k, f ≫ j = x • (i ≫ f') := by
  obtain ⟨c, rfl⟩ := hf
  obtain ⟨d, rfl⟩ := hf'
  obtain ⟨x, hx⟩ := h
  refine ⟨c * x * ((d⁻¹ : kˣ) : k), ?_⟩
  simp [hx, smul_smul, mul_assoc]

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M M' : TangleMarking T} {c : Fin r}

/-- **Markings that differ by one step of a mark agree.** -/
theorem IsMarkTurn.agree (h : IsMarkTurn M M' c) (hes : M.HasEssentialAnnuli k)
    (cupBase : ∀ (m : Fin r → ℕ) (a : ℕ) (ha : a ≤ m c) (S : M.SoloMoves k m c a ha)
      (S' : M'.SoloMoves k m c a ha) (τ : Fin r → ℤ)
      (E : M.colourArrow k (τ - Pi.single c 1) m ⟶ M'.colourArrow k (τ - Pi.single c 1) m),
      IsWindowIso (2 * M.stepLevel c 0) 3 3 E →
      ∀ V : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ,
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V → ∃ x : k,
        eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S.run.birth τ ≫
            S.run.slide 0 τ =
          x • (E ≫ eqToHom (M'.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫
            S'.run.birth τ ≫ V))
    (capBase : ∀ (m : Fin r → ℕ) (a : ℕ) (ha : a ≤ m c) (S : M.SoloMoves k m c a ha)
      (S' : M'.SoloMoves k m c a ha) (τ : Fin r → ℤ)
      (E : M.colourArrow k (τ + Pi.single c 1) m ⟶ M'.colourArrow k (τ + Pi.single c 1) m),
      IsWindowIso (2 * M.stepLevel c 0) 3 3 E →
      ∀ V : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ,
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V → ∀ G : M.soloObj k ha 2 τ ⟶ M.soloObj k ha 1 τ,
      S.run.slide 0 τ ≫ G = 𝟙 _ → ∃ x : k,
        V ≫ G ≫ S.run.death τ ≫
            eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫ E =
          x • (S'.run.death τ ≫
            eqToHom (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1)))) :
    Agree k M M' := by
  choose δ e he hdot using fun m => h.exists_shiftIso (k := k) m
  refine ⟨fun t m => e m t, fun i m => if i = c then δ m else 1,
    fun g i a b t t' m m' hn hm hd ho f f' hf hf' => ?_⟩
  by_cases hg : g = .dot
  · subst hg
    obtain rfl : m = m' := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      exacts [hn.symm.trans hm, (ho j hj).2]
    simp only [DottedTLGen.dom, DottedTLGen.degree] at hn hd
    exact ⟨_, fun _ => rfl,
      hdot m i a t t' (by omega) hd.symm (fun l hl => (ho l hl).1) f f' hf hf'⟩
  suffices key : ∃ x : kˣ, f ≫ (e m' t').hom = (x : k) • ((e m t).hom ≫ f') from
    key.imp fun x hx => ⟨fun e => absurd e hg, hx⟩
  by_cases hi : i = c
  swap
  · exact h.exists_smul_away hi hg hn hm hd ho (e m t) (e m' t') (he m t) (he m' t') hf hf'
  subst hi
  refine exists_unit_of_exists_smul (hes g i a b t t' m m' hg hn hm hd ho f hf) ?_
  obtain ⟨N, hN⟩ : ∃ N, (M.path i).length = N + 2 :=
    ⟨(M.path i).length - 2, by have := M.one_lt_length_path i; omega⟩
  rcases g with ⟨⟩ | _ | _
  · exact absurd rfl hg
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
    have ha : a ≤ m i := by omega
    obtain rfl : m' = addTwo m i := funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp [addTwo]; omega
      · simp [addTwo, hl, (ho l hl).2]
    obtain rfl : t' = t := funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      exacts [by omega, (ho l hl).1.symm]
    obtain ⟨τ, rfl⟩ : ∃ τ, t' = τ - Pi.single i 1 :=
      ⟨t' + Pi.single i 1, (add_sub_cancel_right _ _).symm⟩
    obtain ⟨S⟩ := M.nonempty_soloMoves k (m := m) ha
    obtain ⟨S'⟩ := M'.nonempty_soloMoves k (m := m) ha
    obtain ⟨x, hx⟩ := h.exists_smul_cupMap ha S S' τ hN (he (addTwo m i) _)
      (cupBase m a ha S S' τ _ (he m _))
    have hi2 : addTwo m i i = m i + 2 := by simp [addTwo]
    exact exists_smul_of_units
      (M.exists_unit_of_isBirthMovie i ha hi2 rfl (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩)
        hf (S.isBirthMovie_cupMap τ))
      (M'.exists_unit_of_isBirthMovie i ha hi2 rfl (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩)
        hf' (S'.isBirthMovie_cupMap τ)) ⟨x, hx⟩
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
    have ha : a ≤ m' i := by omega
    obtain rfl : m = addTwo m' i := funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp [addTwo]; omega
      · simp [addTwo, hl, (ho l hl).2]
    obtain rfl : t' = t := funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      exacts [by omega, (ho l hl).1.symm]
    obtain ⟨τ, rfl⟩ : ∃ τ, t' = τ + Pi.single i 1 :=
      ⟨t' - Pi.single i 1, (sub_add_cancel _ _).symm⟩
    obtain ⟨S⟩ := M.nonempty_soloMoves k (m := m') ha
    obtain ⟨S'⟩ := M'.nonempty_soloMoves k (m := m') ha
    obtain ⟨x, hx⟩ := h.exists_smul_capMap ha S S' τ hN (he (addTwo m' i) _)
      (capBase m' a ha S S' τ _ (he m' _))
    have hi2 : addTwo m' i i = m' i + 2 := by simp [addTwo]
    exact exists_smul_of_units
      (M.exists_unit_of_isDeathMovie i ha hi2 rfl (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩)
        hf (S.isDeathMovie_capMap τ))
      (M'.exists_unit_of_isDeathMovie i ha hi2 rfl (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩)
        hf' (S'.isDeathMovie_capMap τ)) ⟨x, hx⟩

end TangleMarking

end FoamCat

end
