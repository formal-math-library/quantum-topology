/-
The signs of the strips of cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MovedSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BareStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LinkDiscSigns

/-!
# Signs of leading strips

If cobordisms tend to the trivial one, a strip from a chord to itself has nearly the linearised
equation of the cylinder over this chord.  The cylinder over the end of a capping operator has the
sign one, and so have these strips.

## Main results

* `KnotContact.Cobordism.Disc.IsStrip.exists_hasSign`: the sign of a strip is that of one with its
  puncture at the origin.
* `KnotContact.IsNearTrivial.eventually_sign_eq_one`: strips near cylinders have the sign one.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

/-- The sign of a strip is that of a strip with its puncture at the origin. -/
theorem Cobordism.Disc.IsStrip.exists_hasSign {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {D : C.Disc}
    {a : LinkChord K₁ p₁} {b : LinkChord K₀ p₀} (hD : D.IsStrip a b) (hdeg : a.degree = b.degree)
    (hC : C.IsShort) (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    (hreg : ∀ D : C.Disc, D.IsStrip a b → D.problem.IsRegular) {top E : EndOperator}
    (htop : IsCapping J₁ a top) (hE : IsCapping J₀ b E) {σ : ℤˣ}
    (hσ : D.HasSign top (fun _ => E) σ) :
    ∃ D' : C.Disc, D'.IsStrip a b ∧ (∀ i, D'.puncture i = 0) ∧ D'.HasSign top (fun _ => E) σ := by
  obtain ⟨k, x, u, a', ch, hu⟩ := D
  obtain ⟨rfl, rfl, hch⟩ := hD
  obtain rfl : ch = fun _ => .inl b := funext hch
  change C.target.HasSign x u _ ![_, _] _ _ _ at hσ
  have hsym (x : Fin 1 → ℝ) (u : ℂ → Phase) : C.target.symmetries x u 2 =
      ![C.target.scalingField x u, C.target.translationField x u] := by
    funext i
    fin_cases i <;> rfl
  have hmove (q : ℍ) := hu.comp_affine C.apply_apply
    ⟨_, (a'.isCylinderMap false).lift C.map.symm⟩ (fun _ => ⟨_, b.isCylinderMap false⟩) q.im_pos
      q.re
  have H : C.target.HasDiscSigns (conormalCone K₀ ∪ fibreCone p₀) (C.upperCylinder a' false)
      (fun _ : Fin 1 => C.endCylinder (.inl b)) (a'.radial J₁) top (fun _ => E) 2 :=
    C.hasDiscSigns hC hJ₀ hJ₁ h₀ h₁
      (fun {x u} hu => hreg ⟨1, x, u, a', _, hu⟩ ⟨rfl, rfl, fun _ => rfl⟩) (by simp [hdeg]) htop
        fun _ => hE
  have hq (q : ℍ × ℝ) (z : ℍ) : u (q.1.im * z + q.1.re) =
      HalfMap.move q.1.toSL2R (1 ^ q.2) hu.halfMap z := by
    rw [← coe_toSL2R_smul, Real.one_rpow]
    exact Prod.ext rfl (one_smul ℝ _).symm
  let w : ℍ := ⟨x 0 + Complex.I, by simp⟩
  refine ⟨⟨1, _, _, a', fun _ => .inl b, hmove w⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun i => ?_, ?_⟩
  · simp [w, Subsingleton.elim i 0, UpperHalfPlane.re]
  · have h := H.hasSign_move (fun {x u} hu => hsym x u ▸ Cobordism.Disc.isSolution_symmetryFields
      ⟨1, x, u, a', _, hu⟩ hC hJ₀.1 hJ₁.1 h₀.notMem) hu one_pos (fun q => ⟨_, _, hmove q.1, hq q⟩)
        ((hsym x u).symm ▸ hσ) (hmove w) (hq (w, 0))
    rwa [hsym] at h

variable {K : SpaceKnot} {p : Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {C : ∀ n, Cobordism K p (J n) K p (J' n)} {R R' : ℝ}
  {X : Type} {M : CountData K p X}

/-- **Strips near cylinders have the sign one.** -/
theorem IsNearTrivial.eventually_sign_eq_one (h : IsNearTrivial C R J₀)
    (hmap : ∀ n, (C n).map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) (hJ₀ : IsCylindrical J₀)
    (hlim : StructureTendsto R' J J₀) (hC : ∀ n, (C n).IsGeneric M M id) :
    ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (x : X), D.IsStrip (M.chord x) (M.chord x) → ∀ σ : ℤˣ,
      D.HasSign (M.cap x) (fun _ => M.cap x) σ → σ = 1 := by
  have hnd := (hC 0).lower.hasMorseLinkChords
  have := hnd.finite_linkChord
  have hX : Finite X := Finite.of_injective _ (hC 0).lower.injective
  suffices ∀ x, ∀ᶠ n in atTop, ∀ D : (C n).Disc, D.IsStrip (M.chord x) (M.chord x) → ∀ σ : ℤˣ,
      D.HasSign (M.cap x) (fun _ => M.cap x) σ → σ = 1 from
    (eventually_all.2 this).mono fun n hn D x => hn x D
  intro x
  by_contra hcon
  simp only [not_eventually, not_forall] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  choose D hD σ hσ hne using hbad
  have hE (n) := (hC n).lower.isCapping x
  have hE' (n) := (hC n).upper.isCapping x
  -- the punctures are moved to the origin
  have key (m) := (hD m).exists_hasSign rfl (hC _).isShort (hC _).lower.isAdmissible
    (hC _).upper.isAdmissible hnd hnd
    (fun D hD => (hC _).isRegular ⟨D, (x, fun _ => x), hD.1, hD.2.2⟩) (hE' _) (hE _) (hσ m)
  choose D' hD' h0 hσ' using key
  -- the linearised equations tend to that of the cylinder
  obtain ⟨ρ, hρ⟩ := (hE 0).2.1.2
  obtain ⟨ε, hε, hone⟩ := ((hE 0).isCap hnd).exists_eq_one_of_isClose_cylinder hρ.isStatic
  obtain ⟨m, hm⟩ := ((h.comp hφ).eventually_isClose_cylinder (fun _ => hmap _) hnd.notMem
    (hlim.comp hφ.tendsto_atTop) (fun n => (hE _).2.1.1) (fun n => (hE' _).2.1.1)
    hJ₀ (fun n => (hE (φ n)).2.1.2) hρ.isStatic ((M.chord x).radial (J 0)) hD' h0 hε).exists
  have h1 := (hD' m).hasSign_bare (hC _).isShort hnd hnd (hE' _) (hE _) (hσ' m)
  have h2 := hD' m
  have h3 := h0 m
  revert hm h1 h2 h3
  generalize D' m = D₁
  rintro hm ⟨h1, h2, h3, h4⟩ h5 h6
  obtain ⟨k, y, u, a, b, hu⟩ := D₁
  obtain ⟨rfl, rfl, hb⟩ := h5
  obtain rfl : y = fun _ => 0 := funext h6
  have h7 : (M.chord x).radial (J' (φ m)) = (M.chord x).radial (J 0) := by
    rw [LinkChord.radial_eq (hE' _).2.1.1, LinkChord.radial_eq (hE _).2.1.1]
  refine hne m (hone _ _ hm ?_ ?_ ?_ Fin.elim0 (σ m) ?_) <;> rw [← h7]
  exacts [h1, h2, h3, h4 _]

end KnotContact

end
