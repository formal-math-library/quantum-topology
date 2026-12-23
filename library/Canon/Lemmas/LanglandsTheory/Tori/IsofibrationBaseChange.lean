import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.LanglandsTheory.Tori.EquivalentPullbacks

/-!
# Base change of an isofibration along an equivalence

The base change of an isofibration along an equivalence is an equivalence (Lurie, *Higher topos
theory*, 3.3.1.3).

## Main results

* `LanglandsTheory.isEquivalence_pullbackPrecomp`: base change along an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsSpectral

namespace LanglandsTheory

variable {A K R R' : SSet.{u}} {r : A ⟶ K}

/-- The map of base changes along a map of the bases. -/
noncomputable abbrev pullbackPrecomp (r : A ⟶ K) (φ : R' ⟶ R) (g : R ⟶ K) :
    pullback r (φ ≫ g) ⟶ pullback r g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ φ)
    (by rw [pullback.condition, Category.assoc])

/-- A base change of an isofibration to a quasicategory is a quasicategory. -/
theorem quasicategory_pullback (hr : InfinityCat.IsIsofibration r) [Quasicategory R]
    (g : R ⟶ K) : Quasicategory (pullback r g : SSet.{u}) :=
  (hr.of_isPullback (IsPullback.of_hasPullback r g)).1

/-- Base change along a map of the base that is naturally equivalent to the identity is an
equivalence. -/
theorem isEquivalence_pullbackPrecomp_of_areNaturallyEquivalent [Quasicategory R]
    (hr : InfinityCat.IsIsofibration r) {χ : R ⟶ R} (h : AreNaturallyEquivalent (𝟙 R) χ)
    (g : R ⟶ K) : IsEquivalence (pullbackPrecomp r χ g) := by
  have := hr.1
  have := hr.2.1
  have := quasicategory_pullback hr g
  have := quasicategory_pullback hr (χ ≫ g)
  obtain ⟨t, t₀, t₁, ht⟩ := h
  obtain ⟨e, he, H, H₀, H₁, Hr, hH⟩ := exists_isEquivalenceOver_pullback hr (t ≫ g)
    (g₀ := g) (g₁ := χ ≫ g) (by rw [reassoc_of% t₀]) (by rw [reassoc_of% t₁]) (ht.image g)
  let P : SSet.{u} := pullback r g
  let J : P ⊗ Δ[1] ⟶ pullback r g :=
    pullback.lift H (pullback.snd r g ▷ Δ[1] ≫ t) (by rw [Hr, Category.assoc])
  have sq := IsPullback.of_hasPullback r g
  have hP : InnerFibration (pullback.snd r g) := (hr.of_isPullback sq).2.2.1
  refine IsEquivalence.of_comp_left he.isEquivalence
    ((isEquivalence_identity P).of_areNaturallyEquivalent
      ⟨J, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, fun k => ?_⟩)
  · rw [Category.assoc, pullback.lift_fst, H₀, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, t₀, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, pullback.lift_fst, H₁, Category.assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, t₁, Category.assoc,
      pullback.lift_snd, reassoc_of% he.1]
  · refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hP _ ?_ ?_)
    · refine IsCoCartesianEdge.of_isPullback sq ?_
      have e₁ : (pullback.fst r g).app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ J)) =
          yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
      rw [Edge.mk'_edge, e₁]
      exact isCoCartesianEdge_of_isInvertibleEdge hr.2.2.1 (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (hH k))
    · have e₂ : (pullback.snd r g).app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ J)) =
          yonedaEquiv (lift (SSet.const ((pullback.snd r g).app _ k)) (𝟙 Δ[1]) ≫ t) := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd, lift_whiskerRight_assoc,
          const_comp]
      rw [Edge.mk'_edge, e₂]
      exact (isInvertibleEdge_iff_edge _).1 (ht _)

/-- A map with an equivalence after it and one before it is an equivalence. -/
theorem isEquivalence_middle {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    (hab : IsEquivalence (a ≫ b)) (hbc : IsEquivalence (b ≫ c)) : IsEquivalence b := by
  obtain ⟨-, hY, G₁, -, h₁⟩ := hab
  obtain ⟨hX, -, G₂, h₂, -⟩ := hbc
  refine ⟨hX, hY, G₁ ≫ a, ?_, by simpa only [Category.assoc] using h₁⟩
  have h₃ : AreNaturallyEquivalent (b ≫ G₁ ≫ a) (b ≫ G₁ ≫ a ≫ b ≫ c ≫ G₂) := by
    simpa only [Category.assoc, Category.comp_id] using h₂.comp_left (b ≫ G₁ ≫ a)
  have h₄ : AreNaturallyEquivalent (b ≫ G₁ ≫ a ≫ b ≫ c ≫ G₂) (b ≫ c ≫ G₂) := by
    simpa only [Category.assoc, Category.id_comp] using
      (h₁.comp_right (c ≫ G₂)).comp_left b
  exact (h₂.trans (by simpa only [Category.assoc] using (h₃.trans h₄).symm))

/-- A map between base changes that twists the base by `φ` is an equivalence when base change
along `φ` is, for any choice of the base changes. -/
theorem isEquivalence_of_isPullback_precomp {P P' : SSet.{u}} {φ : R' ⟶ R} {g : R ⟶ K}
    (h : IsEquivalence (pullbackPrecomp r φ g)) {g' : R' ⟶ K} {f' : P' ⟶ A} {p' : P' ⟶ R'}
    {f : P ⟶ A} {p : P ⟶ R} (sq' : IsPullback f' p' r g') (sq : IsPullback f p r g)
    (hg : g' = φ ≫ g) (u : P' ⟶ P) (hu₁ : u ≫ f = f') (hu₂ : u ≫ p = p' ≫ φ) :
    IsEquivalence u := by
  subst hg
  have e : u = sq'.isoPullback.hom ≫ pullbackPrecomp r φ g ≫ sq.isoPullback.inv :=
    sq.hom_ext
      (by
        rw [Category.assoc, Category.assoc, sq.isoPullback_inv_fst]
        exact hu₁.trans (sq'.isoPullback_hom_fst.symm.trans
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)))
      (by
        rw [Category.assoc, Category.assoc, sq.isoPullback_inv_snd]
        exact hu₂.trans ((congrArg (· ≫ φ) sq'.isoPullback_hom_snd.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm))))
  rw [e]
  exact h.iso_comp_iso sq'.isoPullback sq.isoPullback.symm

/-- **The base change of an isofibration along an equivalence is an equivalence.** -/
theorem isEquivalence_pullbackPrecomp (hr : InfinityCat.IsIsofibration r) {φ : R' ⟶ R}
    (hφ : IsEquivalence φ) (g : R ⟶ K) : IsEquivalence (pullbackPrecomp r φ g) := by
  obtain ⟨_, _, ψ, h₁, h₂⟩ := hφ
  have h : ∀ {M N : SSet.{u}} [Quasicategory N] (a : N ⟶ M) (b : M ⟶ N) (f : N ⟶ K),
      AreNaturallyEquivalent (𝟙 N) (a ≫ b) →
        IsEquivalence (pullbackPrecomp r a (b ≫ f) ≫ pullbackPrecomp r b f) := by
    intro M N _ a b f hab
    have := isEquivalence_pullbackPrecomp_of_areNaturallyEquivalent hr hab f
    exact isEquivalence_of_isPullback_precomp this (IsPullback.of_hasPullback r (a ≫ b ≫ f))
      (IsPullback.of_hasPullback r f) (Category.assoc a b f).symm _
      (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst])
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc])
  have hψφ := h ψ φ g h₂.symm
  exact IsEquivalence.of_comp_left
    (isEquivalence_middle (h φ ψ (φ ≫ g) h₁) hψφ) hψφ

/-- A composite of isofibrations is one. -/
theorem isIsofibration_comp {D : SSet.{u}} {q : K ⟶ D} (hr : InfinityCat.IsIsofibration r)
    (hq : InfinityCat.IsIsofibration q) : InfinityCat.IsIsofibration (r ≫ q) := by
  refine ⟨hr.1, hq.2.1, ⟨innerFibrations.comp_mem _ _ hr.2.2.1.mem hq.2.2.1.mem⟩,
    fun x y f hf => ?_⟩
  obtain ⟨y', e₁, he₁, h₁⟩ := hq.2.2.2 (r.app _ x) y f hf
  obtain ⟨x', e, he, h⟩ := hr.2.2.2 x y' e₁ he₁
  exact ⟨x', e, he, (congrArg (q.app _) h).trans h₁⟩

/-- Equivalences over the base of inner fibrations compose. -/
theorem isEquivalenceOver_comp {X Y Z D : SSet.{u}} [Quasicategory X] [Quasicategory Z]
    {p : X ⟶ D} {q : Y ⟶ D} {q' : Z ⟶ D} [InnerFibration p] [InnerFibration q']
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEquivalenceOver p q f) (hg : IsEquivalenceOver q q' g) :
    IsEquivalenceOver p q' (f ≫ g) := by
  obtain ⟨hf₀, f', hf', hf₁, hf₂⟩ := hf
  obtain ⟨hg₀, g', hg', hg₁, hg₂⟩ := hg
  refine ⟨by rw [Category.assoc, hg₀, hf₀], g' ≫ f', by rw [Category.assoc, hf', hg'], ?_, ?_⟩
  · refine areNaturallyEquivalentOver_trans hf₁ ?_
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left f
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) f' hf' hg₁)
  · refine areNaturallyEquivalentOver_trans ?_ hg₂
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left g'
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := q') g hg₀ hf₂)

end LanglandsTheory
