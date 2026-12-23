import Canon.Lemmas.InfinityCat.ColimitSkeleta.Union

/-!
# Limits of towers of corepresented left fibrations

Over a quasicategory with colimits of small graphs, the limit of a tower of left fibrations, with
left fibrations as transition maps, has a strongly initial vertex as soon as all its stages have
one: the corepresenting objects form a sequence, and the limit is the slice under it up to trivial
fibrations, so it is corepresented by the colimit of the sequence.

See more: Lurie, *Higher topos theory*, proof of Proposition 4.4.3.2 and Corollary 4.2.3.10.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_of_tower`: the theorem.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.altSlice

noncomputable section

namespace LanglandsSpectral

namespace tower

variable {C : SSet.{u}} {L : ℕ → SSet.{u}} {π : ∀ n, L n ⟶ C} {r : ∀ n, L (n + 1) ⟶ L n}
  {cv : ∀ n, (L n) _⦋0⦌} {e : ∀ n, (Δ[1] : SSet.{u}) ⟶ L n}
  (he₀ : ∀ n, intervalZero ≫ e n = const (cv n))
  (he₁ : ∀ n, intervalOne ≫ e n = const (cv (n + 1)) ≫ r n)

/-- The objects over one edge between corepresenting vertices. -/
abbrev leg (n : ℕ) : SSet.{u} :=
  pullback (postcomp (r n) (rfl : (const (cv (n + 1)) : Δ[0] ⟶ L (n + 1)) ≫ r n = _))
    (restrictTo intervalOne (he₁ n))

/-- The start of an object over an edge. -/
abbrev legStart (n : ℕ) : leg he₁ n ⟶ altSlice (const (cv n) : Δ[0] ⟶ L n) :=
  pullback.snd _ _ ≫ restrictTo intervalZero (he₀ n)

/-- The end of an object over an edge. -/
abbrev legEnd (n : ℕ) : leg he₁ n ⟶ altSlice (const (cv (n + 1)) : Δ[0] ⟶ L (n + 1)) :=
  pullback.fst _ _

variable (π)

/-- The image in the base of an object over an edge. -/
abbrev legEdge (n : ℕ) : leg he₁ n ⟶ altSlice (e n ≫ π n) :=
  pullback.snd _ _ ≫ postcomp (π n) rfl

include he₁ in
/-- The end of the image of an edge. -/
theorem intervalOne_comp (hrπ : ∀ n, r n ≫ π n = π (n + 1)) (n : ℕ) :
    intervalOne ≫ e n ≫ π n = const (cv (n + 1)) ≫ π (n + 1) := by
  rw [reassoc_of% (he₁ n), hrπ]

include he₀ in
/-- The start of the image of an edge. -/
theorem intervalZero_comp (n : ℕ) : intervalZero ≫ e n ≫ π n = const (cv n) ≫ π n := by
  rw [reassoc_of% (he₀ n)]

variable {π}

/-- The two ends of an object over an edge agree. -/
theorem legStart_forget (n : ℕ) :
    legStart he₀ he₁ n ≫ forget _ = (legEnd he₁ n ≫ forget _) ≫ r n := by
  simp only [Category.assoc, restrictTo_forget]
  rw [← postcomp_forget (r n) (rfl : (const (cv (n + 1)) : Δ[0] ⟶ L (n + 1)) ≫ r n = _),
    pullback.condition_assoc, restrictTo_forget]

variable {U E : SSet.{u}} {ω : ∀ n, E ⟶ L n} {p : ∀ n, U ⟶ leg he₁ n}
  (hU : ∀ n, p (n + 1) ≫ legStart he₀ he₁ (n + 1) = p n ≫ legEnd he₁ n)
  (glue : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ leg he₁ n),
    (∀ n, y (n + 1) ≫ legStart he₀ he₁ (n + 1) = y n ≫ legEnd he₁ n) →
      ∃ f : Z ⟶ U, ∀ n, f ≫ p n = y n)
  (ext : ∀ {Z : SSet.{u}} (f g : Z ⟶ U), (∀ n, f ≫ p n = g ≫ p n) → f = g)

include hU glue ext in
/-- The chain of objects over the edges is trivially fibred over the limit of the tower. -/
theorem exists_trivialFibration_limit [∀ n, Quasicategory (L n)]
    (hr : ∀ n, leftFibrations (r n)) (hω : ∀ n, ω (n + 1) ≫ r n = ω n)
    (glueE : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ L n), (∀ n, y (n + 1) ≫ r n = y n) →
      ∃ f : Z ⟶ E, ∀ n, f ≫ ω n = y n)
    (extE : ∀ {Z : SSet.{u}} (f g : Z ⟶ E), (∀ n, f ≫ ω n = g ≫ ω n) → f = g)
    (hcv : ∀ n, IsStronglyInitial (cv n)) :
    ∃ Φ : U ⟶ E, trivialFibrations Φ := by
  have hstart : ∀ n, p (n + 1) ≫ legStart he₀ he₁ (n + 1) ≫ forget _ =
      p n ≫ legEnd he₁ n ≫ forget _ := fun n => by
    rw [← Category.assoc, hU, Category.assoc]
  obtain ⟨Φ, hΦ⟩ := glueE (fun n => p n ≫ legStart he₀ he₁ n ≫ forget _) fun n => by
    rw [hstart, legStart_forget, Category.assoc, Category.assoc]
  refine ⟨Φ, trivialFibrations_chainMap hU glue ext (φ := fun n => forget _) (a := r)
    (b := fun n => 𝟙 (L (n + 1))) (ψ := fun n => legEnd he₁ n ≫ forget _)
    (legStart_forget he₀ he₁) (fun n => (Category.comp_id _).symm)
    (trivialFibrations_forget_const_point (hcv 0)) (fun n => ?_)
    (ω := fun n => ω (n + 1)) (fun n => (hω (n + 1)).trans (Category.comp_id _).symm)
    (fun f g h => extE f g fun n => ?_) (fun n => (hΦ (n + 1)).trans (hstart n))⟩
  · exact trivialFibrations_of_comp
      (leftFibrations_leg_apex (hr n) (he₀ n) (he₁ n) (legStart_forget he₀ he₁ n))
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
        (IsPullback.of_hasPullback _ _) (trivialFibrations_forget_const_point (hcv n)))
      (by
        rw [pullback.lift_snd]
        exact MorphismProperty.comp_mem (W := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _
          (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
            (trivialFibrations_restrictTo_intervalOne (he₁ n)))
          (trivialFibrations_forget_const_point (hcv (n + 1))))
  · rw [← hω n, ← Category.assoc, ← Category.assoc, h n]

include hU glue ext in
/-- The chain of objects over the edges is trivially fibred over the slice under the spine of
their images. -/
theorem exists_trivialFibration_spine [Quasicategory C] [∀ n, Quasicategory (L n)]
    (hπ : ∀ n, leftFibrations (π n)) (hr : ∀ n, leftFibrations (r n))
    (hrπ : ∀ n, r n ≫ π n = π (n + 1)) {ρ : InfinityCat.spine ⟶ C}
    (hι : ∀ n, spineIncl n ≫ ρ = e n ≫ π n)
    (hιc : ∀ n, restrictTo (spineIncl (n + 1)) (hι _) ≫
        restrictTo intervalZero (intervalZero_comp π he₀ _) =
      restrictTo (spineIncl n) (hι n) ≫ restrictTo intervalOne (intervalOne_comp π he₁ hrπ n))
    (glueP : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ altSlice (e n ≫ π n)),
      (∀ n, y (n + 1) ≫ restrictTo intervalZero (intervalZero_comp π he₀ _) =
        y n ≫ restrictTo intervalOne (intervalOne_comp π he₁ hrπ n)) →
        ∃ f : Z ⟶ altSlice ρ, ∀ n, f ≫ restrictTo (spineIncl n) (hι n) = y n)
    (extP : ∀ {Z : SSet.{u}} (f g : Z ⟶ altSlice ρ),
      (∀ n, f ≫ restrictTo (spineIncl n) (hι n) = g ≫ restrictTo (spineIncl n) (hι n)) → f = g) :
    ∃ Ψ : U ⟶ altSlice ρ, trivialFibrations Ψ := by
  let b : ℕ → ((Δ[0] : SSet.{u}) ⟶ C) := fun n => const (cv n) ≫ π n
  have h₁ : ∀ n, intervalOne ≫ e n ≫ π n = b (n + 1) := intervalOne_comp π he₁ hrπ
  have h₀ : ∀ n, intervalZero ≫ e n ≫ π n = b n := intervalZero_comp π he₀
  have hs' : ∀ n, legStart he₀ he₁ n ≫ postcomp (π n) (rfl : _ = b n) =
      legEdge π he₁ n ≫ restrictTo intervalZero (h₀ n) := fun n => by
    simp only [Category.assoc]
    rw [restrictTo_postcomp (π n) intervalZero (he₀ n) (rfl : e n ≫ π n = _) (rfl : _ = b n)]
  have ht' : ∀ n, legEnd he₁ n ≫ postcomp (π (n + 1)) (rfl : _ = b (n + 1)) =
      legEdge π he₁ n ≫ restrictTo intervalOne (h₁ n) := fun n => by
    have hb : ((const (cv (n + 1)) : Δ[0] ⟶ L (n + 1)) ≫ r n) ≫ π n = b (n + 1) := by
      rw [Category.assoc, hrπ]
    simp only [Category.assoc]
    rw [postcomp_congr (hrπ n).symm, ← postcomp_postcomp (r n) (π n) rfl hb,
      pullback.condition_assoc,
      restrictTo_postcomp (π n) intervalOne (he₁ n) (rfl : e n ≫ π n = _) hb]
  obtain ⟨Ψ, hΨ⟩ := glueP (fun n => p n ≫ legEdge π he₁ n) fun n =>
    calc (p (n + 1) ≫ legEdge π he₁ (n + 1)) ≫ restrictTo intervalZero (h₀ (n + 1))
        = (p (n + 1) ≫ legStart he₀ he₁ (n + 1)) ≫ postcomp (π (n + 1)) rfl :=
          (Category.assoc _ _ _).trans ((congrArg _ (hs' (n + 1)).symm).trans
            (Category.assoc _ _ _).symm)
      _ = (p n ≫ legEnd he₁ n) ≫ postcomp (π (n + 1)) rfl := congrArg (· ≫ _) (hU n)
      _ = (p n ≫ legEdge π he₁ n) ≫ restrictTo intervalOne (h₁ n) :=
          (Category.assoc _ _ _).trans ((congrArg _ (ht' n)).trans (Category.assoc _ _ _).symm)
  exact ⟨Ψ, trivialFibrations_chainMap hU glue ext
    (φ := fun n => postcomp (π n) (rfl : _ = b n))
    (a := fun n => restrictTo intervalZero (h₀ n))
    (b := fun n => restrictTo intervalOne (h₁ n)) (ψ := legEdge π he₁) hs' ht'
    (trivialFibrations_postcomp_vertex (hπ 0) _ rfl)
    (fun n => trivialFibrations_of_comp
      (leftFibrations_leg_postcomp (hπ n) (hr n) (he₀ n) (he₁ n) rfl (h₀ n) (hs' n))
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
        (IsPullback.of_hasPullback _ _) (trivialFibrations_postcomp_vertex (hπ n) _ rfl))
      (by
        rw [pullback.lift_snd]
        exact trivialFibrations_leg (hπ n) (hrπ n ▸ hπ (n + 1)) _ _ (he₁ n)))
    (ω := fun n => restrictTo (spineIncl n) (hι n)) hιc extP hΨ⟩

end tower

/-- **The limit of a tower of left fibrations with strongly initial vertices has one**, if the
base has colimits of small graphs. -/
theorem exists_isStronglyInitial_of_tower {C : SSet.{u}} [Quasicategory C]
    (hgraph : ∀ (P : SSet.{u}) [∀ m, Small.{w} (P.obj m)] [P.HasDimensionLT 2] (p : P ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    {L : ℕ → SSet.{u}} (π : ∀ n, L n ⟶ C) (hπ : ∀ n, leftFibrations (π n))
    (r : ∀ n, L (n + 1) ⟶ L n) (hr : ∀ n, leftFibrations (r n))
    (hrπ : ∀ n, r n ≫ π n = π (n + 1)) (hL : ∀ n, ∃ x : (L n) _⦋0⦌, IsStronglyInitial x)
    {E : SSet.{u}} (ω : ∀ n, E ⟶ L n) (hω : ∀ n, ω (n + 1) ≫ r n = ω n)
    (glueE : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ L n), (∀ n, y (n + 1) ≫ r n = y n) →
      ∃ f : Z ⟶ E, ∀ n, f ≫ ω n = y n)
    (extE : ∀ {Z : SSet.{u}} (f g : Z ⟶ E), (∀ n, f ≫ ω n = g ≫ ω n) → f = g) :
    ∃ x : E _⦋0⦌, IsStronglyInitial x := by
  choose cv hcv using hL
  have : ∀ n, Quasicategory (L n) := fun n =>
    have := (hπ n).innerFibration
    quasicategory_of_innerFibration (π n)
  choose e he₀ he₁ using fun n =>
    exists_edge_of_isStronglyInitial (hcv n) (const (cv (n + 1)) ≫ r n)
  obtain ⟨U, p, hU, glue, ext⟩ :=
    exists_chainLimit (tower.legStart he₀ he₁) (tower.legEnd he₁)
  obtain ⟨ρ, hι, hιc, glueP, extP⟩ := exists_spine _ _ (tower.intervalOne_comp π he₁ hrπ)
    (tower.intervalZero_comp π he₀)
  obtain ⟨Φ, hΦ⟩ :=
    tower.exists_trivialFibration_limit he₀ he₁ hU glue ext hr hω glueE extE hcv
  obtain ⟨Ψ, hΨ⟩ := tower.exists_trivialFibration_spine he₀ he₁ hU glue ext hπ hr hrπ hι hιc
    glueP extP
  exact (exists_isStronglyInitial_iff_of_trivialFibration hΦ).1
    ((exists_isStronglyInitial_iff_of_trivialFibration hΨ).2 (hgraph InfinityCat.spine ρ))

end LanglandsSpectral

end
