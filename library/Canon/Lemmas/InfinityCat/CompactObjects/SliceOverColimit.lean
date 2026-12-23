import Canon.Lemmas.InfinityCat.CompactObjects.SliceOver

/-!
# Restriction of cocones: functoriality and sequential unions

Restriction of cocones with vertex in a family is functorial in the diagram, and cocones on a
sequential union of diagrams are the compatible sequences of cocones on the stages.

## Main results

* `InfinityCat.sliceOver.restrict_comp`, `InfinityCat.sliceOver.restrict_id`: functoriality.
* `InfinityCat.sliceOver.exists_glue_seq`, `InfinityCat.sliceOver.glue_seq_ext`: unions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.sliceOver

variable {D K N N' N'' Z : SSet.{u}} {π : K ⟶ D} {q : N ⟶ D}

/-- Restriction along equal maps. -/
theorem restrict_congr {i i' : N' ⟶ N} (e : i = i') {q' : N' ⟶ D} (h : i ≫ q = q') :
    restrict π i h = restrict π i' (e ▸ h) := by
  subst e
  rfl

/-- Restrictions compose. -/
@[reassoc]
theorem restrict_comp (i : N' ⟶ N) (j : N'' ⟶ N') {q' : N' ⟶ D} (h : i ≫ q = q') {q'' : N'' ⟶ D}
    (h' : j ≫ q' = q'') : restrict π i h ≫ restrict π j h' =
      restrict π (j ≫ i) (by rw [Category.assoc, h, h']) := by
  obtain ⟨G, h₀, h₁, hG⟩ := exists_hom_eq (𝟙 (sliceOver π q))
  rw [← Category.id_comp (restrict π i h ≫ _), ← Category.id_comp (restrict π (j ≫ i) _), ← hG,
    ← Category.assoc, hom_restrict, hom_restrict, hom_restrict]
  congr 1

/-- Restriction along the identity. -/
theorem restrict_id (h : 𝟙 N ≫ q = q) : restrict π (𝟙 N) h = 𝟙 _ := by
  obtain ⟨G, h₀, h₁, hG⟩ := exists_hom_eq (𝟙 (sliceOver π q))
  rw [← Category.id_comp (restrict π _ h)]
  conv_rhs => rw [← hG]
  conv_lhs => rw [← hG, hom_restrict]
  congr 1

/-- Restriction along an isomorphism is one. -/
theorem isIso_restrict (i : N' ⟶ N) [IsIso i] {q' : N' ⟶ D} (h : i ≫ q = q') :
    IsIso (restrict π i h) := by
  have h' : inv i ≫ q' = q := by rw [← h, IsIso.inv_hom_id_assoc]
  refine ⟨restrict π (inv i) h', ?_, ?_⟩
  · rw [restrict_comp, restrict_congr (IsIso.inv_hom_id i), restrict_id]
  · rw [restrict_comp, restrict_congr (IsIso.hom_inv_id i), restrict_id]

section Sequence

variable {T : ℕ ⥤ SSet.{u}} {c : Cocone T} (hc : IsColimit c) (q₁ : c.pt ⟶ D)

include hc in
/-- A compatible sequence of cocones on the stages is a cocone on the union. -/
theorem exists_glue_seq (a : ∀ m, Z ⟶ sliceOver π (c.ι.app m ≫ q₁))
    (h : ∀ m, a (m + 1) ≫ restrict π (T.map (homOfLE m.le_succ)) (c.w_assoc _ q₁) = a m) :
    ∃ f : Z ⟶ sliceOver π q₁, ∀ m, f ≫ restrict π (c.ι.app m) rfl = a m := by
  have key := fun m => exists_hom_eq (a m)
  choose G g₀ g₁ hG using key
  have hp : ∀ m, a m ≫ proj π _ = a 0 ≫ proj π _ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih, ← h m, Category.assoc, restrict_proj]
  let F := cylinderFunctor Z
  have hstep : ∀ m, F.map (T.map (homOfLE m.le_succ)) ≫ G (m + 1) = G m := fun m => by
    have h' := h m
    rw [← hG m, ← hG (m + 1), hom_restrict] at h'
    exact hom_inj h'
  let s : Cocone (T ⋙ F) := ⟨D,
    { app := G
      naturality := fun m m' φ => by
        have hle := leOfHom φ
        rw [show φ = homOfLE hle from Subsingleton.elim _ _]
        change F.map (T.map (homOfLE hle)) ≫ G m' = G m ≫ 𝟙 D
        rw [Category.comp_id]
        induction m', hle using Nat.le_induction with
        | base => simp
        | succ m' hle ih =>
          rw [← homOfLE_comp hle m'.le_succ, T.map_comp, F.map_comp_assoc, hstep, ih (homOfLE hle)] }⟩
  let Gc : F.obj c.pt ⟶ D := (isColimitOfPreserves F hc).desc s
  have hGc : ∀ m, F.map (c.ι.app m) ≫ Gc = G m := fun m => (isColimitOfPreserves F hc).fac s m
  have hR := isColimitOfPreserves (tensorRight Z) hc
  have e₀ : ι₀ ≫ Gc = fst c.pt Z ≫ q₁ := hR.hom_ext fun m => by
    change (c.ι.app m ▷ Z) ≫ ι₀ ≫ Gc = (c.ι.app m ▷ Z) ≫ _
    rw [← ι₀_comp_assoc, show (c.ι.app m ▷ Z) ▷ Δ[1] ≫ Gc = G m from hGc m, g₀]
    exact (whiskerRight_fst_assoc _ _ _).symm
  have e₁ : ι₁ ≫ Gc = snd c.pt Z ≫ (a 0 ≫ proj π _) ≫ π := hR.hom_ext fun m => by
    change (c.ι.app m ▷ Z) ≫ ι₁ ≫ Gc = (c.ι.app m ▷ Z) ≫ _
    rw [← ι₁_comp_assoc, show (c.ι.app m ▷ Z) ▷ Δ[1] ≫ Gc = G m from hGc m, g₁, hp]
    exact (whiskerRight_snd_assoc _ _ _).symm
  refine ⟨hom Gc _ e₀ e₁, fun m => ?_⟩
  rw [hom_restrict]
  conv_rhs => rw [← hG m]
  congr 1
  · exact hGc m
  · exact (hp m).symm

include hc in
/-- A cocone on a union is determined by its restrictions to the stages. -/
theorem glue_seq_ext (f f' : Z ⟶ sliceOver π q₁)
    (h : ∀ m, f ≫ restrict π (c.ι.app m) rfl = f' ≫ restrict π (c.ι.app m) rfl) : f = f' := by
  have hp : f ≫ proj π q₁ = f' ≫ proj π q₁ := by
    simpa only [Category.assoc, restrict_proj] using congrArg (· ≫ proj π _) (h 0)
  obtain ⟨G, h₀, h₁, hf⟩ := exists_hom_eq f
  obtain ⟨G', h₀', h₁', hf'⟩ := exists_hom_eq f'
  rw [← hf, ← hf'] at h ⊢
  simp only [hom_restrict] at h
  congr 1
  exact (isColimitOfPreserves (cylinderFunctor Z) hc).hom_ext fun m => hom_inj (h m)

end Sequence

end InfinityCat.sliceOver
