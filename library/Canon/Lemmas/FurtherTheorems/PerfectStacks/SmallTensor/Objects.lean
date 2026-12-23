import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.IdempotentColimitRetract
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.SmallModelOfRetracts
import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.TriangulatedPart
import Canon.FurtherTheorems.PerfectStacks.SmallTensor

/-!
# Small stable idempotent complete infinity-categories

Small stable idempotent complete infinity-categories are invariant under equivalence.  The compact
objects of a compactly generated stable infinity-category span one.  An infinity-category with
all small coproducts is one only if it is zero, by Cantor's argument.

## Main results

* `FurtherTheorems.PerfectStacks.IsSmallStable.of_isEquivalence`: invariance.
* `FurtherTheorems.PerfectStacks.isSmallStable_compactObjects`: compact objects.
* `FurtherTheorems.PerfectStacks.IsSmallStable.isZeroVertex`: the size of a cocomplete one.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Pretriangulated Opposite InfinityCat
  InfinityFoundations
open scoped Cardinal

namespace FurtherTheorems.PerfectStacks

/-- An infinity-category equivalent to an idempotent complete one is idempotent complete. -/
theorem isIdempotentComplete_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) (hX : SSet.IsIdempotentComplete X) :
    SSet.IsIdempotentComplete Y := by
  intro q
  obtain ⟨_, _, G, -, hG⟩ := id hF
  obtain ⟨c, hc⟩ := hX (q ≫ G)
  have h := (hF.isColimitCocone_comp_iff (ι₁_coconeCylinder c)).2 (isColimitCocone_of_sset hc)
  have e := hG.comp_left q
  rw [Category.comp_id, ← Category.assoc, ← ι₀_coconeCylinder c, Category.assoc] at e
  obtain ⟨h', x', h₀, hh', -⟩ := h.exists_of_areNaturallyEquivalent e
  obtain ⟨c', hc', hx'⟩ := exists_coconeCylinder_eq (p := q) h' x' h₀ hh'.1
  exact ⟨c', IsColimitCocone.sset (by rw [hc', hx']; exact hh')⟩

/-- **Invariance.**  An infinity-category equivalent to an object of `st` is an object of `st`. -/
theorem IsSmallStable.of_isEquivalence {X Y : SSet.{u}} (hX : IsSmallStable.{w} X) {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) : IsSmallStable.{w} Y := by
  obtain ⟨hs, hi, S, hS, G, hG⟩ := hX
  have := hF.1
  have := hF.2.1
  exact ⟨isStableCategory_of_isEquivalence hF hs, isIdempotentComplete_of_isEquivalence hF hi,
    S, hS, G ≫ F, hG.comp hF⟩

/-- An initial object is compact. -/
theorem isCardinalCompact_of_isHomInitial {C : SSet.{u}} [Quasicategory C] {z : C _⦋0⦌}
    (hz : IsHomInitial C z) : SSet.IsCardinalCompact.{w} ℵ₀ z := by
  have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2⟩
  exact IsColimitCocone.isCardinalCompact Cardinal.isRegular_aleph0
    (J := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))
    (by
      have : IsEmpty (Σ n, ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).nonDegenerate n) :=
        ⟨fun s => s.2.1.2⟩
      exact hasCardinalLT_of_finite _ _ le_rfl)
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty (SSet.const z) z).2
      (isStronglyInitial_of_isHomInitial hz)) fun j => isEmptyElim j

/-- The compact objects of a stable infinity-category span a stable one, and its inclusion is
exact. -/
theorem isStableCategory_compactObjects {C : SSet.{u}} (hC : IsStableCategory C) :
    IsStableCategory (InfinityCat.fullSubcomplex C
        {x | SSet.IsCardinalCompact.{w} ℵ₀ x} : SSet.{u}) ∧
      SSet.IsRightExact (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{w} ℵ₀ x}).ι := by
  have := hC.quasicategory
  let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC (suspensionShiftIso hC)
  let K : ObjectProperty (hoFunctor.obj C) := fun X => SSet.IsCardinalCompact.{w} ℵ₀ X.as.as
  obtain ⟨z, hz⟩ := hC.exists_zero
  obtain ⟨_, _⟩ := isTriangulated_of_iff_isCardinalCompact (suspensionShiftIso hC)
    (fun _ => Iff.rfl) hC
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
    ⟨z, isCardinalCompact_of_isHomInitial hz.1⟩ K fun _ => Iff.rfl
  exact isStableCategory_of_isTriangulated hC (suspensionShiftIso hC) (fun _ h => h) K

/-- **Compact objects.**  The compact objects of a compactly generated stable infinity-category are
an object of `st`. -/
theorem isSmallStable_compactObjects {C : SSet.{u}} (hC : IsStableCategory C)
    (hg : InfinityCat.IsCompactlyGenerated.{w} C) :
    IsSmallStable.{w} (InfinityCat.fullSubcomplex C
      {x | SSet.IsCardinalCompact.{w} ℵ₀ x} : SSet.{u}) := by
  have := hC.quasicategory
  obtain ⟨-, hco, hloc, S, _, -, hgen⟩ := hg
  refine ⟨(isStableCategory_compactObjects hC).1, isIdempotentComplete_fullSubcomplex
    (fun p => hco idemShape (fun _ => Countable.toSmall _) p) fun r hy =>
      isCardinalCompact_of_retract r hy, ?_⟩
  refine (hasSmallFillers_of_locallySmall hloc).exists_isEquivalence_of_retract S fun x hx => ?_
  obtain ⟨K, hK, p, c, hfil, hp, hc, rfl⟩ := hgen x
  obtain ⟨k, g, ℓ, -, hgℓ⟩ := (isColimitCocone_of_sset hc).exists_factor_of_isCardinalCompact hx hK
    hfil (IsCardinalFiltered.nonempty_vertex le_rfl hfil) (Edge.id _)
  have e : (ι₀ ≫ coconeCylinder c).app _ k = p.app _ k := by rw [ι₀_coconeCylinder]
  exact ⟨_, e ▸ hp k, ⟨⟨_, _, hgℓ.trans (Truncated.HomotopyCategory.homMk_id _)⟩⟩⟩

/-- **Size.**  An object of `st` in which all small coproducts exist is zero: were `x` not zero,
then the functions from a model's set of arrows to two elements would embed into this set, as maps
to `x` from a coproduct of copies of `x`. -/
theorem IsSmallStable.isZeroVertex {C : SSet.{u}} [UnivLE.{w, u}] (h : IsSmallStable.{w} C)
    (hco : SSet.IsCocomplete.{w} C) (x : C _⦋0⦌) : IsZeroVertex C x := by
  classical
  obtain ⟨hC, -, S, hS, F, hF⟩ := h
  have := hC.quasicategory
  have := hF.1
  let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have : HasCoproducts.{w} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts hco
  by_contra hx
  let X : hoFunctor.obj C := hoObj x
  have hne : 𝟙 X ≠ 0 := fun h0 => by
    obtain ⟨z, hz⟩ := hC.exists_zero
    exact hx (isZeroVertex_of_iso
      ((isZero_hoObj_of_isZeroVertex hz).iso ((IsZero.iff_id_eq_zero X).2 h0)) hz)
  let J := Shrink.{w} (S _⦋1⦌)
  let P : hoFunctor.obj C := ∐ fun _ : J => X
  have := isEquivalence_hoFunctor_map hF
  let Φ := (hoFunctor.map F).toFunctor
  have hobj : ∀ Y : hoFunctor.obj C, ∃ a : S _⦋0⦌, Nonempty (Φ.obj (hoObj a) ≅ Y) := fun Y => by
    obtain ⟨a, ha⟩ := Truncated.HomotopyCategory.mk_surjective (Φ.objPreimage Y)
    exact ⟨a, ⟨eqToIso (congrArg Φ.obj ha) ≪≫ Φ.objObjPreimageIso Y⟩⟩
  obtain ⟨a, ⟨ea⟩⟩ := hobj P
  obtain ⟨b, ⟨eb⟩⟩ := hobj X
  have hedge : ∀ m : P ⟶ X, ∃ e : Edge a b,
      Φ.map (Truncated.HomotopyCategory.homMk e.toTruncated) = ea.hom ≫ m ≫ eb.inv := fun m => by
    obtain ⟨n, hn⟩ := Φ.map_surjective (ea.hom ≫ m ≫ eb.inv)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq n
    exact ⟨e, hn⟩
  choose e he using hedge
  let d : Set J → (P ⟶ X) := fun s => Sigma.desc fun j => if j ∈ s then 𝟙 X else 0
  refine Function.cantor_injective (fun s => equivShrink _ (e (d s)).edge) fun s t hst => ?_
  have h₁ : d s = d t := by
    have h := (he _).symm.trans ((congrArg (fun e : Edge a b =>
      Φ.map (Truncated.HomotopyCategory.homMk e.toTruncated))
        (Edge.ext ((equivShrink _).injective hst))).trans (he _))
    exact (cancel_mono eb.inv).1 ((cancel_epi ea.hom).1 h)
  ext j
  have h₂ := congrArg (Sigma.ι (fun _ : J => X) j ≫ ·) h₁
  simp only [d, Sigma.ι_desc] at h₂
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

end FurtherTheorems.PerfectStacks
