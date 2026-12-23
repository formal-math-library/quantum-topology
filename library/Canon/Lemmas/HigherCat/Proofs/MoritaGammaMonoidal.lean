/-
Every Morita `Γ`-object is a symmetric monoidal structure on the Morita category.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.RelativeTensor
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ShortShapes
import Canon.Lemmas.HigherCat.AlgGammaUnique
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FibrantCompletion

/-!
# Morita `Γ`-objects are symmetric monoidal structures on the Morita category

A Morita `Γ`-object of a symmetric monoidal ∞-category `q` is a `Γ`-object of `(n + 1)`-uple
simplicial spaces which receives, level by level, a completion from the underlying `(n + 1)`-fold
Segal spaces of the composite algebras in the powers of `q`. For `1 ≤ n` this file shows that it is
a symmetric monoidal complete `(n + 1)`-fold Segal space, and that its underlying space is the
higher Morita category of the `Δⁿ`-monoidal ∞-category which `q` gives.

## Main results

* `HigherCat.IsMoritaGamma.isSymmetricMonoidalComplete`: a Morita `Γ`-object is symmetric monoidal.
* `HigherCat.IsMoritaGamma.isHigherMoritaCategory`: its value at the object with one element beside
  the base point is a higher Morita category.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.Rectification

namespace HigherCat

variable {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- A Morita `Γ`-object receives levelwise completions from a `Γ`-object of composite algebras
whose Segal morphisms are levelwise weak equivalences. -/
theorem IsMoritaGamma.exists_isAlgGamma (hn : 1 ≤ n) (h : IsMoritaGamma q n B)
    (hpq : IsDeltaOfSymmetric q p) :
    ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : Y ⋙ underlyingSegal (n + 1) ⟶ B),
      IsAlgGamma q n Y ∧ (∀ m, IsNUpleSegal (Y.obj m)) ∧ (∀ m, IsCompletion (i.app m)) ∧
      ∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), IsWeakEquivalence
        (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K) := by
  obtain ⟨hq, hg, Y, i, hY, hi⟩ := h
  have := hpq.innerFibration hq
  obtain ⟨Y', hY', sY', hprod, -⟩ := Bridge.exists_isAlgGamma_of_comparison hq
    (isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n) hpq
    (fun _ D r hr => hg D r (hpq.of_isUnderlyingMonoidal hr)) hn
  obtain ⟨e⟩ := hY'.exists_natIso hY
  exact ⟨Y', Functor.whiskerRight e.hom _ ≫ i, hY', sY', fun m =>
    (hi m).levelwise_comp (fun K => ((hi m).1.of_iso
        ((underlyingSegal (n + 1)).mapIso (e.app m)).symm).1.kanComplex_obj 0 K.unop)
      (fun K => (hi m).1.1.kanComplex_obj 0 K.unop)
      fun K => isWeakEquivalence_of_isIso (((underlyingSegal (n + 1)).map (e.hom.app m)).app K),
    hprod⟩

/-- **Morita `Γ`-objects are symmetric monoidal**: a Morita `Γ`-object is a symmetric monoidal
complete `(n + 1)`-fold Segal space. -/
theorem IsMoritaGamma.isSymmetricMonoidalComplete (hn : 1 ≤ n) (h : IsMoritaGamma q n B) :
    IsSymmetricMonoidalComplete B := by
  obtain ⟨Y, i, -, sY, hi, hprod⟩ := h.exists_isAlgGamma hn
    (p := pullback.snd q (NDelta.cut.{u} n)) ⟨_, IsPullback.of_hasPullback _ _⟩
  have kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K) := fun m K => (sY m).kanComplex_obj 0 K.unop
  have hs : ∀ m, IsNFoldSegal ((underlyingSegal (n + 1)).obj (Y.obj m)) := fun m => (hi m).1
  have kZ : ∀ m K, SSet.KanComplex (((underlyingSegal (n + 1)).obj (Y.obj m)).obj K) :=
    fun m K => (hs m).1.kanComplex_obj 0 K.unop
  refine FurtherProofs.CatC.isSymmetricMonoidalComplete_of_isCompletion
    ⟨hs, fun m => isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kZ m)
      (kanComplex_pi_obj _ fun _ => kZ _)
      ((Bridge.forall_isWeakEquivalence_pi_lift_iff _ _).1
        (Bridge.isWeakEquivalence_pi_lift_underlyingSegal Y kY _ (hprod m)))⟩ kZ i hi

/-- **The underlying space of a Morita `Γ`-object is the Morita category**: it is a higher Morita
category of every `Δⁿ`-monoidal ∞-category `p` which comes from `q`. -/
theorem IsMoritaGamma.isHigherMoritaCategory (hn : 1 ≤ n) (h : IsMoritaGamma q n B)
    (hpq : IsDeltaOfSymmetric q p) : IsHigherMoritaCategory p (B.obj (1 : ℕ)) := by
  have hq := h.1
  refine ⟨hpq.isDeltaMonoidal hq,
    fun _ D r hr => h.2.1 D r (hpq.of_isUnderlyingMonoidal hr), ?_⟩
  obtain ⟨Y, i, hY, sY, hi, -⟩ := h.exists_isAlgGamma hn hpq
  obtain ⟨e, he, hrlp⟩ := exists_trivialFibration_deltaPower_one q hq.isCoCartesianFibration hpq
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hrlp
  have := hpq.innerFibration hq
  obtain ⟨ι, hι⟩ := hY
  obtain ⟨j, hj⟩ : IsAlgUple (deltaPower.proj q n (1 : ℕ)) (Y.obj (1 : ℕ)) :=
    isAlgUple_of_range_eq_image _ _ (ι.app (1 : ℕ)) (hι _)
  have hQ := Checks.MoritaMapping.predStable_isComposite hj
  have hc : ∀ I M, DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I M ↔
      DeltaAlg.IsComposite p I (M ≫ e) := fun I M => by
    rw [← he]
    exact DeltaAlg.isComposite_comp_iff_of_rlp hrlp p I M
  have hP := Bridge.predStable_of_rlp hrlp he hQ fun I M _ => hc I M
  have hs' : s ≫ deltaPower.proj q n (1 : ℕ) = p := by rw [← he, reassoc_of% hs]
  have hcs : ∀ I (M : NDelta.over.{u} I ⟶ C), DeltaAlg.IsComposite p I M →
      DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I (M ≫ s) := fun I M hM => by
    rwa [hc, Category.assoc, hs, Category.comp_id]
  let f := Bridge.predUpleMap s hP hQ hs' fun I M _ => hcs I M
  let g := Bridge.predUpleMap e hQ hP he fun I M _ => (hc I M).1
  have hfg : f ≫ g = 𝟙 _ := (cancel_mono (Bridge.predUpleIncl hP)).1 <| by
    rw [Category.assoc, Bridge.predUpleMap_predUpleIncl, ← Category.assoc,
      Bridge.predUpleMap_predUpleIncl, Category.assoc, ← Functor.map_comp, hs]
    simp
  obtain ⟨θ⟩ := Bridge.nonempty_iso_predUple hQ ⟨j, hj⟩
  have := Bridge.innerFibration_deltaPower_proj hq (n := n) (1 : ℕ)
  have kP := Bridge.kanComplex_predUple_obj hP
  have kY : ∀ K, SSet.KanComplex ((Y.obj (1 : ℕ)).obj K) :=
    fun K => (sY (1 : ℕ)).kanComplex_obj 0 K.unop
  have hf : ∀ K, IsWeakEquivalence (f.app K) := fun K =>
    (isWeakEquivalence_of_rlp_monomorphisms (Bridge.rlp_predUpleMap e hQ hP he hrlp
      (fun I M _ => (hc I M).1) (fun I M _ => (hc I M).2) K)).of_comp_right <| by
        rw [← NatTrans.comp_app, hfg]
        exact isWeakEquivalence_of_isIso _
  exact ⟨Bridge.predUple hP, (underlyingSegal (n + 1)).map (f ≫ θ.inv) ≫ i.app (1 : ℕ),
    Bridge.isAlgUple_predUple hP, (hi (1 : ℕ)).levelwise_comp
      (kanComplex_underlyingSegal_obj _ _ kP) (kanComplex_underlyingSegal_obj _ _ kY)
      (isWeakEquivalence_underlyingSegal_map_app _ _ _ _ kP kY fun K => by
        rw [NatTrans.comp_app]
        exact (hf K).comp (isWeakEquivalence_of_isIso (θ.inv.app K)))⟩

end HigherCat
