import Canon.Lemmas.LanglandsSpectral.HK.Family.PartLevels
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtension

/-!
# Sections over a chain extend from inner horns

For a family with extensions from the parts of partitions and points forming a left fibration over
the operations and the base, sections over a chain extend from the parts with levels up to and
from an inner level.  So they extend from inner horns, and the projection of the family on
correspondences is an inner fibration.

## Main results

* `LanglandsSpectral.extendsFixing_split`
* `LanglandsSpectral.extendsFromParts_horn`
* `LanglandsSpectral.innerFibration_proj_of_leftFibration`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (σ : ComposableArrows O n) (T : SSet.{w})

/-- The points over the parts of a chain and a parameter, over the parts, the base and the
parameter. -/
abbrev toPartsBase : partPoints ω σ ⊗ T ⟶ nerve (SubOperation π σ) ⊗ (B ⊗ T) :=
  lift (fst _ _ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω)
    (lift (fst _ _ ≫ pullback.snd _ _ ≫ β) (snd _ _))

/-- The points over the parts form a left fibration when those over the operations do. -/
theorem leftFibrations_toPartsBase (hW : leftFibrations (lift ω β)) :
    leftFibrations (toPartsBase ω β σ T) := by
  intro A A' i hi
  refine ⟨fun {f g} sq => ?_⟩
  have := hW i hi
  have h₁ : f ≫ fst _ _ ≫ pullback.fst _ ω = i ≫ g ≫ fst _ _ := by
    simpa using sq.w =≫ fst _ _
  have h₂ : f ≫ fst _ _ ≫ pullback.snd _ ω ≫ β = i ≫ g ≫ snd _ _ ≫ fst _ _ := by
    simpa using sq.w =≫ (snd _ _ ≫ fst _ _)
  have h₃ : f ≫ snd _ _ = i ≫ g ≫ snd _ _ ≫ snd _ _ := by
    simpa using sq.w =≫ (snd _ _ ≫ snd _ _)
  have sq' : CommSq (f ≫ fst _ _ ≫ pullback.snd _ ω) i (lift ω β)
      (lift (g ≫ fst _ _ ≫ nerveMap (SubOperation.toOperation σ)) (g ≫ snd _ _ ≫ fst _ _)) :=
    ⟨CartesianMonoidalCategory.hom_ext _ _ (by
      simp only [Category.assoc, lift_fst, ← pullback.condition]
      rw [reassoc_of% h₁]) (by simpa using h₂)⟩
  let L := sq'.lift
  have hL₁ : L ≫ ω = g ≫ fst _ _ ≫ nerveMap (SubOperation.toOperation σ) := by
    simpa using sq'.fac_right =≫ fst _ _
  have hL₂ : L ≫ β = g ≫ snd _ _ ≫ fst _ _ := by
    simpa using sq'.fac_right =≫ snd _ _
  refine ⟨⟨⟨lift (pullback.lift (g ≫ fst _ _) L (by rw [Category.assoc, hL₁]))
    (g ≫ snd _ _ ≫ snd _ _), CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
    CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩⟩⟩
  · rw [Category.assoc, lift_fst]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← h₁, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, sq'.fac_left, Category.assoc]
  · rw [Category.assoc, lift_snd, h₃]
  · simp only [toPartsBase, Category.assoc, lift_fst, lift_fst_assoc, pullback.lift_fst]
  · simp only [toPartsBase, Category.assoc, lift_snd_assoc, lift_fst, lift_fst_assoc,
      pullback.lift_snd_assoc, hL₂]
  · simp only [toPartsBase, Category.assoc, lift_snd]

variable {T} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]

/-- **Extension from the parts split at a level.** Sections over a chain extend from the parts
with levels in a class split at `k`, together with any set of parts closed upwards. -/
theorem extendsFixing_split (hW : leftFibrations (lift ω β)) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) {k : Fin (n + 1)}
    {𝒮 : LowerSet (Finset (Fin (n + 1)))} (h𝒮 : IsSplitAt k 𝒮) {K : Set (SubOperation π σ)}
    (hK : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ K → z ∈ K)
    {P₀ : (partPoints ω σ).Subcomplex} (d : (P₀ : SSet.{w}) ⟶ E)
    (hP₀ : P₀ ≤ (levelsIn σ 𝒮 ⊔ partsIn σ K).preimage (pullback.fst _ ω)) :
    ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ) d
      ((levelsIn σ 𝒮 ⊔ partsIn σ K).preimage (pullback.fst _ ω)) ⊤ := by
  refine ⟨hP₀, le_top, fun T T' f hf _ => ?_⟩
  let q := toPartsBase ω β σ T
  let D : Set ((B ⊗ T) _⦋1⦌) := {e | ∃ t, e.2 = T.σ 0 t}
  let R := splitRegion q 𝒮 K (T'.preimage (snd B T))
  let toRim : (R : SSet.{w}) ⟶
      (rim ((levelsIn σ 𝒮 ⊔ partsIn σ K).preimage (pullback.fst _ ω)) ⊤ T' : SSet.{w}) :=
    Subcomplex.lift R.ι (by
      rintro Δ _ ⟨⟨x, hx⟩, rfl⟩
      exact mem_rim.2 ⟨Set.mem_univ _, hx.symm⟩)
  have hf' : IsPartsSection q (fst B T) p D (toRim ≫ f) :=
    ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      (hf.app_eq (toRim.app Δ x)).trans rfl),
      fun e he => hf.edge (toRim.app _ e) he.1 he.2⟩
  obtain ⟨F, hFp, hFe, hFf⟩ := hf'.exists_extension (leftFibrations_toPartsBase ω β σ T hW) hp
    hpart h𝒮 hK (fun t => (⟨t.2, rfl⟩ : ∃ s, ((B ⊗ T).σ 0 t).2 = T.σ 0 s))
  refine ⟨(over T ⊤).ι ≫ F, ⟨by rw [Category.assoc, hFp]; rfl, fun e hM he => hFe e.1 ⟨hM, he⟩⟩,
    fun Δ x hx => ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hFf Δ) ⟨x, (mem_rim.1 hx).2.symm⟩

/-- Sections over a chain extend from the parts over an inner horn. -/
theorem extendsFromParts_horn (hW : leftFibrations (lift ω β)) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) {σ : ComposableArrows O (n + 1)} {i : Fin (n + 2)}
    (h₀ : 0 < i) (hn : i < Fin.last (n + 1)) :
    ExtendsFromParts ω β p σ Λ[n + 1, i] := by
  have he : (levelsIn σ (hornLevels i) ⊔ partsIn σ ∅).preimage (pullback.fst _ ω) =
      partsOver ω σ Λ[n + 1, i] := by
    rw [partsOver_horn]
    refine Subfunctor.ext (funext fun Δ => Set.ext fun x => ⟨fun h => h.elim id fun h => ?_,
      Or.inl⟩)
    exact (h 0).elim
  unfold ExtendsFromParts
  rw [← he]
  exact extendsFixing_split ω β σ hW hp hpart (isSplitAt_hornLevels h₀ hn)
    (fun _ _ _ h => h.elim) _ bot_le

/-- **The family on correspondences is an inner fibration** over the category of operators, when
the points form a left fibration over operations and base and the family has extensions from
the parts of partitions. -/
theorem innerFibration_proj_of_leftFibration (hW : leftFibrations (lift ω β))
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p) :
    InnerFibration (correspondenceFamily.proj ω β p) :=
  innerFibration_correspondenceFamily_proj ω β p fun _ _ h₀ hn _ =>
    extendsFromParts_horn ω β hW hp hpart h₀ hn

end LanglandsSpectral
