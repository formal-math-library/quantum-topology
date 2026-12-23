import Canon.Lemmas.InfinityCat.CompactObjects.SliceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Cocones with a variable vertex in a family

For a map `π : K ⟶ D` and a diagram `q : N ⟶ D`, the simplicial set `sliceOver π q` is
`D^{q/} ×_D K`: cocones under `q` whose vertex is a value of `π`.  When `D` is a quasicategory it
is left fibred over `K`, restriction along monomorphisms is a left fibration, and it turns a
union of cells into a fibre product.

## Main definitions and results

* `InfinityCat.sliceOver`, `InfinityCat.sliceOver.hom`: maps into it are cylinders.
* `InfinityCat.sliceOver.leftFibrations_restrict`: restriction along a monomorphism.
* `InfinityCat.sliceOver.exists_glue`, `InfinityCat.sliceOver.glue_ext`: gluing of cells.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D K N N' Z Z' : SSet.{u}}

/-- The cocones under `q` with vertex in the family `π`. -/
noncomputable abbrev sliceOver (π : K ⟶ D) (q : N ⟶ D) : SSet.{u} :=
  pullback (altSlice.forget q) π

namespace sliceOver

variable {π : K ⟶ D} {q : N ⟶ D}

/-- The index of the vertex of a cocone. -/
noncomputable abbrev proj (π : K ⟶ D) (q : N ⟶ D) : sliceOver π q ⟶ K :=
  pullback.snd _ _

/-- Restriction of cocones along a map of diagrams. -/
noncomputable def restrict (π : K ⟶ D) (i : N' ⟶ N) {q' : N' ⟶ D} (h : i ≫ q = q') :
    sliceOver π q ⟶ sliceOver π q' :=
  pullback.map _ _ _ _ (altSlice.restrict i q ≫ eqToHom (by rw [h])) (𝟙 _) (𝟙 _)
    (by subst h; simp [altSlice.restrict_forget]) (by simp)

/-- Restriction keeps the index of the vertex. -/
@[reassoc (attr := simp)]
theorem restrict_proj (i : N' ⟶ N) {q' : N' ⟶ D} (h : i ≫ q = q') :
    restrict π i h ≫ proj π q' = proj π q :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- A family of cocones from a cylinder and the family of indices of the vertices. -/
noncomputable def hom (G : (N ⊗ Z) ⊗ Δ[1] ⟶ D) (c : Z ⟶ K) (h₀ : ι₀ ≫ G = fst N Z ≫ q)
    (h₁ : ι₁ ≫ G = snd N Z ≫ c ≫ π) : Z ⟶ sliceOver π q :=
  pullback.lift (altSlice.lift G (c ≫ π) h₀ h₁) c (altSlice.lift_forget' _ _ _ _)

/-- The indices of the vertices of a family given by a cylinder. -/
@[reassoc (attr := simp)]
theorem hom_proj (G : (N ⊗ Z) ⊗ Δ[1] ⟶ D) (c : Z ⟶ K) (h₀ : ι₀ ≫ G = fst N Z ≫ q)
    (h₁ : ι₁ ≫ G = snd N Z ≫ c ≫ π) : hom G c h₀ h₁ ≫ proj π q = c :=
  pullback.lift_snd _ _ _

/-- Change of parameters of a family given by a cylinder. -/
theorem comp_hom (j : Z' ⟶ Z) (G : (N ⊗ Z) ⊗ Δ[1] ⟶ D) (c : Z ⟶ K)
    (h₀ : ι₀ ≫ G = fst N Z ≫ q) (h₁ : ι₁ ≫ G = snd N Z ≫ c ≫ π) :
    j ≫ hom G c h₀ h₁ = hom ((N ◁ j) ▷ Δ[1] ≫ G) (j ≫ c)
      (by rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc])
      (by rw [ι₁_comp_assoc, h₁, whiskerLeft_snd_assoc, Category.assoc]) := by
  apply pullback.hom_ext
  · simp only [hom, Category.assoc, pullback.lift_fst, altSlice.comp_lift]
  · simp only [hom, Category.assoc, pullback.lift_snd]

/-- Restriction of a family given by a cylinder. -/
theorem hom_restrict (i : N' ⟶ N) {q' : N' ⟶ D} (h : i ≫ q = q') (G : (N ⊗ Z) ⊗ Δ[1] ⟶ D)
    (c : Z ⟶ K) (h₀ : ι₀ ≫ G = fst N Z ≫ q) (h₁ : ι₁ ≫ G = snd N Z ≫ c ≫ π) :
    hom G c h₀ h₁ ≫ restrict π i h = hom ((i ▷ Z) ▷ Δ[1] ≫ G) c
      (by rw [ι₀_comp_assoc, h₀, whiskerRight_fst_assoc, h])
      (by rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc]) := by
  subst h
  apply pullback.hom_ext
  · simp only [hom, restrict, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      eqToHom_refl, Category.comp_id, altSlice.lift_restrict]
  · change (_ ≫ restrict π i rfl) ≫ proj π _ = _ ≫ proj π _
    rw [Category.assoc, restrict_proj, hom_proj, hom_proj]

/-- Every family of cocones is given by a cylinder. -/
theorem exists_hom_eq (f : Z ⟶ sliceOver π q) :
    ∃ (G : (N ⊗ Z) ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ G = fst N Z ≫ q)
      (h₁ : ι₁ ≫ G = snd N Z ≫ (f ≫ proj π q) ≫ π), hom G (f ≫ proj π q) h₀ h₁ = f := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq (f ≫ pullback.fst _ _)
  have hv : v = (f ≫ proj π q) ≫ π := by
    have := congrArg (· ≫ altSlice.forget q) hG
    simp only [altSlice.lift_forget', Category.assoc, pullback.condition] at this
    rw [this, Category.assoc]
  subst hv
  refine ⟨G, h₀, h₁, pullback.hom_ext ?_ ?_⟩
  · simpa only [hom, pullback.lift_fst] using hG
  · simp only [hom, Category.assoc]
    erw [pullback.lift_snd]

/-- A family of cocones determines its cylinder. -/
theorem hom_inj {G G' : (N ⊗ Z) ⊗ Δ[1] ⟶ D} {c c' : Z ⟶ K} {h₀ : ι₀ ≫ G = fst N Z ≫ q}
    {h₁ : ι₁ ≫ G = snd N Z ≫ c ≫ π} {h₀' : ι₀ ≫ G' = fst N Z ≫ q}
    {h₁' : ι₁ ≫ G' = snd N Z ≫ c' ≫ π} (h : hom G c h₀ h₁ = hom G' c' h₀' h₁') : G = G' := by
  have := congrArg (· ≫ pullback.fst _ _) h
  simp only [hom, pullback.lift_fst] at this
  exact (altSlice.eq_of_lift_eq this).1

/-- The cocones under a diagram are left fibred over the indices of their vertices. -/
theorem leftFibrations_proj [Quasicategory D] : leftFibrations (proj π q) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    (IsPullback.of_hasPullback (altSlice.forget q) π)
    (altSlice.leftFibrations_forget q)

/-- Restriction of cocones along a monomorphism is a left fibration. -/
theorem leftFibrations_restrict [Quasicategory D] (i : N' ⟶ N) [Mono i] {q' : N' ⟶ D}
    (h : i ≫ q = q') : leftFibrations (restrict π i h) := by
  subst h
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) (f := pullback.fst _ _)
    (g := altSlice.restrict i q) (f' := pullback.fst _ _) ?_ (altSlice.leftFibrations_restrict i q)
  refine IsPullback.of_bot (v₂₁ := proj π (i ≫ q)) (v₂₂ := altSlice.forget (i ≫ q)) (h₃₁ := π)
    ?_ ?_ (IsPullback.of_hasPullback _ π)
  · rw [restrict_proj, altSlice.restrict_forget]
    exact IsPullback.of_hasPullback (altSlice.forget q) π
  · exact (pullback.lift_fst _ _ _).symm

/-- Cocones under an empty diagram are the indices of the vertices. -/
theorem hasLiftingProperty_proj_of_isEmpty (hN : ∀ d, IsEmpty (N.obj d)) {A B : SSet.{u}}
    (i : A ⟶ B) : HasLiftingProperty i (proj π q) := ⟨fun {u v} sq => by
  let G : (N ⊗ B) ⊗ Δ[1] ⟶ D :=
    { app := fun d => ↾fun x => (hN d).elim x.1.1
      naturality := fun d d' φ => by ext x; exact (hN d).elim x.1.1 }
  have h₀ : ι₀ ≫ G = fst N B ≫ q := by ext d x; exact (hN d).elim x.1
  have h₁ : ι₁ ≫ G = snd N B ≫ v ≫ π := by ext d x; exact (hN d).elim x.1
  refine ⟨⟨⟨hom G v h₀ h₁, ?_, hom_proj _ _ _ _⟩⟩⟩
  obtain ⟨G', h₀', h₁', hu⟩ := exists_hom_eq u
  rw [comp_hom, ← hu]
  congr 1
  · ext d x
    exact (hN d).elim x.1.1
  · rw [sq.w]⟩

section Glue

variable {ι : Type u} {A B : ι → SSet.{u}} {j : ∀ c, A c ⟶ B c} {N₀ N₁ : SSet.{u}}
  {t : ∐ A ⟶ N₀} {r : N₀ ⟶ N₁} {b : ∐ B ⟶ N₁} (sq : IsPushout t (Limits.Sigma.map j) r b)
  (q₁ : N₁ ⟶ D)

/-- The functor that makes cylinders of families. -/
noncomputable abbrev cylinderFunctor (Z : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  tensorRight Z ⋙ tensorRight (Δ[1] : SSet.{u})

include sq in
/-- Cocones on the base and on all the cells that agree on the boundaries glue. -/
theorem exists_glue (a : Z ⟶ sliceOver π (r ≫ q₁))
    (g : ∀ c, Z ⟶ sliceOver π (Sigma.ι B c ≫ b ≫ q₁))
    (h : ∀ c, g c ≫ restrict π (j c) rfl = a ≫ restrict π (Sigma.ι A c ≫ t)
      (by rw [Category.assoc, sq.w_assoc, Sigma.ι_map_assoc]))
    (hg : ∀ c, g c ≫ proj π _ = a ≫ proj π _) :
    ∃ f : Z ⟶ sliceOver π q₁, f ≫ restrict π r rfl = a ∧
      ∀ c, f ≫ restrict π (Sigma.ι B c ≫ b) (Category.assoc _ _ _) = g c := by
  obtain ⟨Ga, a₀, a₁, ha⟩ := exists_hom_eq a
  have key := fun c => exists_hom_eq (g c)
  choose Gg g₀ g₁ hG using key
  let F := cylinderFunctor Z
  have hA := isColimitOfPreserves F (coproductIsCoproduct A)
  have hB := isColimitOfPreserves F (coproductIsCoproduct B)
  let Gb : F.obj (∐ B) ⟶ D := hB.desc ⟨D, Discrete.natTrans fun c => Gg c.as⟩
  have hGb : ∀ c, F.map (Sigma.ι B c) ≫ Gb = Gg c := fun c => hB.fac _ ⟨c⟩
  have sqF := sq.map F
  let G : F.obj N₁ ⟶ D := sqF.desc Ga Gb (hA.hom_ext fun ⟨c⟩ => by
    have h' := h c
    rw [← hG c, ← ha, hom_restrict, hom_restrict] at h'
    have h'' := hom_inj h'
    change F.map (Sigma.ι A c) ≫ F.map t ≫ Ga =
      F.map (Sigma.ι A c) ≫ F.map (Limits.Sigma.map j) ≫ Gb
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, Sigma.ι_map, F.map_comp_assoc (j c), hGb]
    exact h''.symm)
  have hGr : F.map r ≫ G = Ga := sqF.inl_desc _ _ _
  have hGbb : ∀ c, F.map (Sigma.ι B c ≫ b) ≫ G = Gg c := fun c => by
    rw [F.map_comp_assoc, sqF.inr_desc, hGb]
  let R := tensorRight Z
  have hB' := isColimitOfPreserves R (coproductIsCoproduct B)
  have e₀ : ι₀ ≫ G = fst N₁ Z ≫ q₁ := by
    refine (sq.map R).hom_ext ?_ (hB'.hom_ext fun ⟨c⟩ => ?_)
    · change (r ▷ Z) ≫ ι₀ ≫ G = (r ▷ Z) ≫ _
      rw [← ι₀_comp_assoc, show (r ▷ Z) ▷ Δ[1] ≫ G = Ga from hGr, a₀, whiskerRight_fst_assoc]
    · change (Sigma.ι B c ▷ Z) ≫ (b ▷ Z) ≫ ι₀ ≫ G = (Sigma.ι B c ▷ Z) ≫ (b ▷ Z) ≫ _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← ι₀_comp_assoc,
        show ((Sigma.ι B c ≫ b) ▷ Z) ▷ Δ[1] ≫ G = Gg c from hGbb c, g₀,
        whiskerRight_fst_assoc, Category.assoc]
  have e₁ : ι₁ ≫ G = snd N₁ Z ≫ (a ≫ proj π _) ≫ π := by
    refine (sq.map R).hom_ext ?_ (hB'.hom_ext fun ⟨c⟩ => ?_)
    · change (r ▷ Z) ≫ ι₁ ≫ G = (r ▷ Z) ≫ _
      rw [← ι₁_comp_assoc, show (r ▷ Z) ▷ Δ[1] ≫ G = Ga from hGr, a₁, whiskerRight_snd_assoc]
    · change (Sigma.ι B c ▷ Z) ≫ (b ▷ Z) ≫ ι₁ ≫ G = (Sigma.ι B c ▷ Z) ≫ (b ▷ Z) ≫ _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← ι₁_comp_assoc,
        show ((Sigma.ι B c ≫ b) ▷ Z) ▷ Δ[1] ≫ G = Gg c from hGbb c, g₁,
        whiskerRight_snd_assoc, hg]
  refine ⟨hom G (a ≫ proj π _) e₀ e₁, ?_, fun c => ?_⟩
  · rw [hom_restrict]
    conv_rhs => rw [← ha]
    congr 1
  · rw [hom_restrict]
    conv_rhs => rw [← hG c]
    congr 1
    · exact hGbb c
    · exact (hg c).symm

include sq in
/-- Cocones are determined by their restrictions to the base and to the cells. -/
theorem glue_ext (f f' : Z ⟶ sliceOver π q₁) (h : f ≫ restrict π r rfl = f' ≫ restrict π r rfl)
    (hc : ∀ c, f ≫ restrict π (Sigma.ι B c ≫ b) (Category.assoc _ _ _) =
      f' ≫ restrict π (Sigma.ι B c ≫ b) (Category.assoc _ _ _)) : f = f' := by
  have hp : f ≫ proj π q₁ = f' ≫ proj π q₁ := by
    simpa only [Category.assoc, restrict_proj] using congrArg (· ≫ proj π (r ≫ q₁)) h
  obtain ⟨G, h₀, h₁, hf⟩ := exists_hom_eq f
  obtain ⟨G', h₀', h₁', hf'⟩ := exists_hom_eq f'
  rw [← hf, ← hf'] at h hc ⊢
  simp only [hom_restrict] at h hc
  congr 1
  let F := cylinderFunctor Z
  exact (sq.map F).hom_ext (hom_inj h)
    ((isColimitOfPreserves F (coproductIsCoproduct B)).hom_ext fun ⟨c⟩ => by
      change F.map (Sigma.ι B c) ≫ F.map b ≫ G = F.map (Sigma.ι B c) ≫ F.map b ≫ G'
      rw [← F.map_comp_assoc, ← F.map_comp_assoc]
      exact hom_inj (hc c))

end Glue

end sliceOver

end InfinityCat
