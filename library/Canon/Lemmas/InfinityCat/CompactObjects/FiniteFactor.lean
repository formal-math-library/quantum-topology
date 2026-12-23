import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.Filtered.ConeClosure
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Finite diagrams of morphisms out of a compact object

If `x` is a compact object and `h` a colimit cocone on a small filtered diagram, every finite
diagram in the space of morphisms from `x` to the apex factors through one leg of `h`, up to a
homotopy (Lurie, *Higher topos theory*, Definition 5.3.4.5).

## Main results

* `SSet.IsCardinalCompact.exists_square`: the factorisation, as a square of homotopies.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

namespace SSet

/-- In a filtered simplicial set every finite diagram has a homotopy to a constant one. -/
theorem IsCardinalFiltered.exists_homotopy_const {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    {K : SSet.{u}} (hK : IsCardinalFiltered.{w} κ K) (A : SSet.{u}) [A.Finite] (s : A ⟶ K) :
    ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := by
  obtain ⟨c⟩ := hK.2 A s ((lift_mk_lt_of_finite A).trans_le (Cardinal.lift_le.2 hκ))
  exact ⟨coconeApex c, coconeCylinder c, ι₀_coconeCylinder c, ι₁_coconeCylinder c⟩

variable {X : SSet.{u}} [Quasicategory X] {κ : Cardinal.{w}}

/-- **Factorisation through a leg.**  A finite diagram of morphisms from a compact object `x` to
the apex of a colimit cocone on a small filtered diagram is, up to a homotopy, a diagram of
morphisms to one value of the diagram followed by the leg there.  The homotopy is the square `Ψ`,
constant at `x` along the first end of its last factor and the leg along the second. -/
theorem IsCardinalCompact.exists_square {x : X _⦋0⦌} (hx : IsCardinalCompact.{w} κ x)
    (hκ : Cardinal.aleph0 ≤ κ) {K : SSet.{u}} [∀ n, Small.{w} (K.obj n)]
    (hK : IsCardinalFiltered.{w} κ K) {h : K ⊗ Δ[1] ⟶ X} {a : X _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h a) {N : SSet.{u}} [N.Finite] (s : N ⊗ Δ[1] ⟶ X)
    (hs₀ : ι₀ ≫ s = const x) (hs₁ : ι₁ ≫ s = const a) :
    ∃ (k : K _⦋0⦌) (Ψ : (N ⊗ Δ[1]) ⊗ Δ[1] ⟶ X),
      (ι₁ ▷ Δ[1]) ≫ Ψ = s ∧ ι₀ ≫ Ψ = const x ∧
        ι₁ ≫ Ψ = snd N Δ[1] ≫ CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ h := by
  obtain ⟨ha, -⟩ := id hh
  obtain ⟨c, hcyl, hapex⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h a rfl ha
  have hc : SSet.IsColimitCocone c := InfinityCat.IsColimitCocone.sset (by rwa [hcyl, hapex])
  let P : (Δ[0] : SSet.{u}) ⟶ X := const x
  let T₀ : SSet.{u} := Δ[0] ⊗ K
  let T : SSet.{u} := T₀ ⊗ Δ[1]
  -- the arrows to the whole cocone, over `K ⊗ Δ[1]`
  let σ : T ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
    CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ snd _ _)
  have : IsIso σ := ⟨CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _), by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [σ]
    · simp [σ], by apply CartesianMonoidalCategory.hom_ext <;> simp [σ]⟩
  let Q : T ⟶ X := σ ≫ coconeHomotopy c
  have hQ : Q = (snd _ _ ▷ Δ[1]) ≫ h := by
    ext n ⟨⟨o, k⟩, t⟩
    exact (coconeHomotopy_app c t k).trans (congrArg (fun φ : K ⊗ Δ[1] ⟶ X => φ.app n (k, t)) hcyl)
  let Z := comma P Q
  let z : Z ⟶ T := comma.toProd P Q ≫ snd _ _
  have hz : leftFibrations z := leftFibrations_comma_const_snd x Q
  -- the part over the diagram is that of compactness
  have hX' : HigherCat.IsWeakEquivalence (pullback.fst z (ι₀ : T₀ ⟶ T)) := by
    obtain ⟨r, sqr⟩ := exists_isPullback_comma_precomp P (coconeHomotopy c) σ (q' := Q) rfl
    have : IsIso r := sqr.isIso_fst_of_isIso
    let u₀ : T₀ ⟶ (Δ[0] : SSet.{u}) ⊗ T :=
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) ι₀
    have sq₁ : IsPullback (pullback.fst z (ι₀ : T₀ ⟶ T)) (pullback.snd z ι₀)
        (comma.toProd P Q) u₀ := by
      have sqs : IsPullback u₀ (𝟙 T₀) (snd (Δ[0] : SSet.{u}) T) (ι₀ : T₀ ⟶ T) := by
        have : IsIso (snd (Δ[0] : SSet.{u}) T) :=
          ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T),
            CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
            lift_snd _ _⟩
        exact IsPullback.of_vert_isIso ⟨by simp [u₀]⟩
      refine IsPullback.of_bot ?_ ?_ sqs
      · simpa using IsPullback.of_hasPullback z (ι₀ : T₀ ⟶ T)
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp only [u₀, z, Category.assoc, lift_snd]
          exact pullback.condition (f := z) (g := (ι₀ : T₀ ⟶ T))
    have e : u₀ ≫ (Δ[0] : SSet.{u}) ◁ σ = (Δ[0] : SSet.{u}) ◁
        CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [u₀, σ, Category.assoc, whiskerLeft_snd, lift_snd_assoc, comp_lift,
          ι₀_snd, ι₀_fst_assoc, comp_const, Category.comp_id]
    have sq₂ := sq₁.paste_horiz sqr
    rw [e] at sq₂
    let i := sq₂.isoPullback
    have hi : pullback.fst z (ι₀ : T₀ ⟶ T) = i.hom ≫ pullback.fst _ _ ≫ (asIso r).symm.hom := by
      rw [reassoc_of% sq₂.isoPullback_hom_fst]
      simp
    rw [hi]
    exact (Ulift.isWeakEquivalence_iff_higherCat _).1
      (IsWeakEquivalence.of_iso_comp_iso (hx K inferInstance _ c hK hc) i (asIso r).symm)
  -- the part over the apex is the product with `K` of the arrows to it
  let L := comma P (const (X := (Δ[0] : SSet.{u})) a)
  let g : L ⟶ Δ[0] := comma.toProd P (const (X := (Δ[0] : SSet.{u})) a) ≫ snd _ _
  have hg : leftFibrations g := leftFibrations_comma_const_snd x _
  have hQ₁ : ι₁ ≫ Q = fst (Δ[0] : SSet.{u}) K ≫ (const a : (Δ[0] : SSet.{u}) ⟶ X) := by
    rw [hQ, ι₁_comp_assoc, ha, comp_const, comp_const]
  let b : L ⊗ K ⟶ T :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (snd L K) ≫ ι₁
  obtain ⟨e, he, hep⟩ := exists_commaCylinder_eq (p := P) (q := Q)
    (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) b)
    (fst L K ▷ Δ[1] ≫ commaCylinder (𝟙 L))
    (by
      rw [ι₀_comp_assoc, ι₀_commaCylinder]
      simp [P])
    (by
      rw [ι₁_comp_assoc, ι₁_commaCylinder]
      simp [b, hQ₁])
  have sq : IsPullback e (g ▷ K) z ι₁ := by
    have hw : e ≫ z = g ▷ K ≫ ι₁ := by
      change e ≫ comma.toProd P Q ≫ snd _ _ = _
      rw [reassoc_of% hep, lift_snd]
      simp only [b]
      congr 1
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    have key : ∀ (s : PullbackCone z (ι₁ : T₀ ⟶ T)), ∃ l : s.pt ⟶ L,
        commaCylinder l = commaCylinder s.fst := fun s => by
      obtain ⟨l, hl, -⟩ := exists_commaCylinder_eq (p := P)
        (q := const (X := (Δ[0] : SSet.{u})) a)
        (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from s.pt)
          (stdSimplex.isTerminalObj₀.from s.pt)) (commaCylinder s.fst)
        (by rw [ι₀_commaCylinder]; simp [P])
        (by
          rw [ι₁_commaCylinder]
          have h := congrArg (· ≫ Q) s.condition
          simp only [z, Category.assoc, hQ₁] at h
          rw [h]
          simp)
      exact ⟨l, hl⟩
    choose l hl using key
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ CartesianMonoidalCategory.lift (l s) (s.snd ≫ snd _ _)) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m h₁ h₂ ↦ ?_)⟩⟩
    · apply comma_hom_ext
      · rw [commaCylinder_comp, he, ← comp_whiskerRight_assoc, lift_fst, ← commaCylinder_comp,
          Category.comp_id, hl]
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · have h : s.fst ≫ comma.toProd P Q ≫ snd _ _ = s.snd ≫ ι₁ := s.condition
          simp only [Category.assoc]
          rw [h, reassoc_of% hep, lift_snd]
          simp only [b, ← Category.assoc]
          congr 1
          exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by simp)
    · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    · apply CartesianMonoidalCategory.hom_ext
      · apply comma_hom_ext
        · rw [lift_fst, hl, ← h₁, commaCylinder_comp m e, he, commaCylinder_comp m (fst L K)]
          conv_lhs => rw [← Category.comp_id (fst L K), commaCylinder_comp]
        · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [lift_snd, ← h₂]
        simp
  obtain ⟨f, hf, hfp⟩ := exists_commaCylinder_eq (p := P)
    (q := const (X := (Δ[0] : SSet.{u})) a)
    (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from N)
      (stdSimplex.isTerminalObj₀.from N)) s
    (by simp [P, hs₀]) (by simp [hs₁])
  obtain ⟨k, w, hw⟩ := Eventual.exists_lift_pathEnd hz hg sq
    (fun A _ t => hK.exists_homotopy_const hκ A t)
    (fun o => by
      let w₀ : ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1] ⟶ T := (const o : (Δ[0] : SSet.{u}) ⟶ _) ▷ K ▷ Δ[1]
      have : IsIso w₀ := by
        have h0 : (const o : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simp only [w₀, h0, MonoidalCategory.id_whiskerRight]
        infer_instance
      have hw₀ : ι₀ ≫ w₀ = (const o : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ▷ K ≫ ι₀ := by
        rw [ι₀_comp]
      have : IsIso (pullback.fst z w₀) := inferInstance
      have sq₀ := (IsPullback.of_hasPullback (pullback.snd z w₀) ι₀).paste_horiz
        (IsPullback.of_hasPullback z w₀)
      rw [show ι₀ ≫ w₀ = (ι₀ : T₀ ⟶ T) by
        rw [hw₀, show (const o : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, MonoidalCategory.id_whiskerRight,
          Category.id_comp]] at sq₀
      let i := sq₀.isoPullback
      have hi : pullback.fst (pullback.snd z w₀) ι₀ =
          i.hom ≫ pullback.fst z (ι₀ : T₀ ⟶ T) ≫ (asIso (pullback.fst z w₀)).symm.hom := by
        rw [reassoc_of% sq₀.isoPullback_hom_fst]
        simp
      show HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd z w₀) ι₀)
      rw [hi]
      exact (Ulift.isWeakEquivalence_iff_higherCat _).1
        (IsWeakEquivalence.of_iso_comp_iso ((Ulift.isWeakEquivalence_iff_higherCat _).2 hX') i _)) f
  let H : N ⊗ Δ[1] ⟶ Z := Eventual.pathEval w
  have hb : w ≫ Eventual.pathBase z =
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from N) (const k) := by
    rw [← Eventual.pathEnd_base sq, reassoc_of% hw]
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  have hH₁ : ι₁ ≫ H = CartesianMonoidalCategory.lift f (const k) ≫ e := by
    rw [← Eventual.pathEnd_comp sq, reassoc_of% hw]
  refine ⟨k, commaCylinder H, ?_, ?_, ?_⟩
  · rw [← commaCylinder_comp, hH₁, commaCylinder_comp, he, ← comp_whiskerRight_assoc, lift_fst,
      ← commaCylinder_comp, Category.comp_id, hf]
  · rw [ι₀_commaCylinder, comp_const, comp_const, comp_const]
  · rw [ι₁_commaCylinder]
    refine (congrArg (fun φ => H ≫ comma.toProd P Q ≫ snd _ _ ≫ φ) hQ).trans ?_
    have hz' : H ≫ z = (w ≫ Eventual.pathBase z) ▷ Δ[1] := Eventual.pathEval_comp w
    rw [show H ≫ comma.toProd P Q ≫ snd _ _ ≫ (snd _ _ ▷ Δ[1]) ≫ h =
      (H ≫ z) ≫ (snd _ _ ▷ Δ[1]) ≫ h by simp only [z, Category.assoc]]
    rw [hz', hb, ← comp_whiskerRight_assoc, lift_snd, ← Category.assoc]
    refine congrArg (· ≫ h) ?_
    ext : 1 <;> simp

end SSet
