/-
The class of the common zeros of functions that change by characters.
-/
import Canon.Lemmas.GromovWitten.ChernClass.CharacterSection
import Canon.Lemmas.GromovWitten.Mumford.EvenRing
import Canon.Lemmas.OpenCochains.Thom.OriginClass
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# The class of the common zeros of functions

A group acts on a space, and functions on the space change by characters of the group.  The product
of the Euler classes of the characters comes from a class of the orbit space relative to the orbits
of the points where one of the functions is not zero.  Where the functions are coordinates, this is
the class of the origin.

## Main definitions

* `GromovWitten.offZeros`: the orbits of the points which are not common zeros.
* `GromovWitten.lineZeroClass`: the class of the zeros of one function.

## Main results

* `GromovWitten.exists_zeroClass`: the class of the common zeros.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {G : Type} [Group G] {Q : Type} [TopologicalSpace Q] [MulAction G Q] {K : Subgroup G}

variable (K) in
/-- The orbits of the points where one of the functions is not zero. -/
def offZeros {ι : Type} (f : ι → C(Q, ℂ)) : Set (OrbitSpace K Q) :=
  toOrbitSpace K '' {x | ∃ i, f i x ≠ 0}

section Line

variable {χ : K →* ℂˣ} {f : C(Q, ℂ)} (hf : ∀ (k : K) x, f (k • x) = (χ k : ℂ) * f x)

/-- The section of a function respects the points off its zeros. -/
theorem mapsTo_characterSection :
    MapsTo (characterSection hf) (toOrbitSpace K '' {x | f x ≠ 0}) (offZero Q K χ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_offZero_iff.2 hx

variable [ContinuousConstSMul G Q] (F : CharacterFrame Q K χ)

/-- The class of the zeros of a function that changes by a character. -/
def lineZeroClass : relativeCohomology ℂ (OrbitSpace K Q) ℂ (toOrbitSpace K '' {x | f x ≠ 0}) 2 :=
  relativeCohomology.map ℂ ℂ 2 (characterSection hf) (mapsTo_characterSection hf)
    (F.lineAtlas.thomClass ℂ)

/-- Its absolute class is the Euler class of the character. -/
theorem forget_lineZeroClass :
    relativeCohomology.forget ℂ _ ℂ _ 2 (lineZeroClass hf F) = F.euler ℂ := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (F.lineAtlas.thomClass ℂ)
  rw [lineZeroClass, relativeCohomology.forget_map, ← map_characterSection_absoluteClass F hf hη,
    ← hη]
  rfl

/-- Along a map from a contractible space it is the pull-back of the class of the origin. -/
theorem map_lineZeroClass {V : Type} [TopologicalSpace V] [ContractibleSpace V] (s : C(V, Q))
    {S : Set V} (hS : MapsTo ((toOrbitSpace K).comp s) S (toOrbitSpace K '' {x | f x ≠ 0}))
    (hS' : MapsTo (f.comp s) S ({0}ᶜ : Set ℂ)) :
    relativeCohomology.map ℂ ℂ 2 ((toOrbitSpace K).comp s) hS (lineZeroClass hf F) =
      relativeCohomology.map ℂ ℂ 2 (f.comp s) hS' (complexClass ℂ) := by
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic V).1 inferInstance
  have h1 : MapsTo ((characterSection hf).comp ((toOrbitSpace K).comp s)) S (offZero Q K χ) :=
    fun x hx => mapsTo_characterSection hf (hS hx)
  have h2 : MapsTo ((characterFibre K χ (s v)).comp (f.comp s)) S (offZero Q K χ) := fun x hx =>
    mapsTo_characterFibre K χ (s v) (hS' hx)
  refine (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ h1).trans ?_
  rw [relativeCohomology.map_eq_of_homotopy ℂ ℂ 2 h1 h2
    ⟨fun p => characterLineMk (s (H p), f (s p.2)), by fun_prop⟩ (fun x => ?_) (fun x => ?_)
      fun t x hx => mem_offZero_iff.2 (hS' hx), ← map_characterFibre_thomClass F (s v)]
  · exact (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ h2).symm
  · exact congrArg (fun y => characterLineMk (s y, f (s x))) (H.apply_zero x)
  · exact congrArg (fun y => characterLineMk (s y, f (s x))) (H.apply_one x)

end Line

section Origin

variable {V : Type} [TopologicalSpace V] {m : ℕ} (π : C(V, Fin (m + 1 + 1) → ℂ))

/-- The first coordinates of a map to the vectors. -/
def initCoords : C(V, Fin (m + 1) → ℂ) :=
  ⟨fun v i => π v i.castSucc, by fun_prop⟩

/-- The last coordinate of a map to the vectors. -/
def lastCoord : C(V, ℂ) :=
  ⟨fun v => π v (Fin.last (m + 1)), by fun_prop⟩

/-- The points where the first coordinates are not all zero are open. -/
theorem isOpen_initCoords (T : Set V) :
    IsOpen (Subtype.val ⁻¹' (initCoords π ⁻¹' {0}ᶜ) : Set ↥(initCoords π ⁻¹' {0}ᶜ ∪ T)) :=
  (isOpen_compl_singleton.preimage (initCoords π).continuous).preimage continuous_subtype_val

/-- The points where the last coordinate is not zero are open. -/
theorem isOpen_lastCoord (T : Set V) :
    IsOpen (Subtype.val ⁻¹' (lastCoord π ⁻¹' {0}ᶜ) : Set ↥(T ∪ lastCoord π ⁻¹' {0}ᶜ)) :=
  (isOpen_compl_singleton.preimage (lastCoord π).continuous).preimage continuous_subtype_val

/-- The pull-back of the class of the origin is the product of those by the first coordinates and
by the last one. -/
theorem map_originClass_succ {S : Set V} (hS : MapsTo π S ({0}ᶜ : Set (Fin (m + 1 + 1) → ℂ)))
    (hid : MapsTo (ContinuousMap.id V) S (initCoords π ⁻¹' {0}ᶜ ∪ lastCoord π ⁻¹' {0}ᶜ)) :
    relativeCohomology.map ℂ ℂ (2 * (m + 1) + 2) (ContinuousMap.id V) hid
      (triadCupProduct (LinearMap.mul ℂ ℂ) (isOpen_initCoords π _) (isOpen_lastCoord π _)
        (relativeCohomology.map ℂ ℂ (2 * (m + 1)) (initCoords π) (mapsTo_preimage _ _)
          (originClass ℂ m))
        (relativeCohomology.map ℂ ℂ 2 (lastCoord π) (mapsTo_preimage _ _) (complexClass ℂ))) =
      relativeCohomology.map ℂ ℂ (2 * (m + 1 + 1)) π hS (originClass ℂ (m + 1)) := by
  let q := (complexSplitLast (m + 1)).comp π
  have hr := map_triadCupProduct (LinearMap.mul ℂ ℂ)
    (isOpen_preimage_over (Y := Fin (m + 1) → ℂ) (isOpen_compl_singleton (x := 0)))
    (isOpen_preimage_off ({0}ᶜ : Set (Fin (m + 1) → ℂ)))
    (isOpen_initCoords π _) (isOpen_lastCoord π _) q
    (mapsTo_preimage q (Prod.fst ⁻¹' {0}ᶜ)) (mapsTo_preimage q (Prod.snd ⁻¹' {0}ᶜ))
    (relativeCohomology.map ℂ ℂ (2 * (m + 1)) ⟨Prod.fst, continuous_fst⟩
      (mapsTo_preimage Prod.fst ({0}ᶜ : Set (Fin (m + 1) → ℂ))) (originClass ℂ m))
    (relativeCohomology.map ℂ ℂ 2 ⟨Prod.snd, continuous_snd⟩
      (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℂ)) (complexClass ℂ))
  have d₀ : relativeCohomology.map ℂ ℂ (2 * (m + 1)) (initCoords π) (mapsTo_preimage _ _)
      (originClass ℂ m) = relativeCohomology.map ℂ ℂ (2 * (m + 1)) q (mapsTo_preimage q _)
        (relativeCohomology.map ℂ ℂ (2 * (m + 1)) ⟨Prod.fst, continuous_fst⟩
          (mapsTo_preimage Prod.fst ({0}ᶜ : Set (Fin (m + 1) → ℂ))) (originClass ℂ m)) :=
    (relativeCohomology.map_map ℂ ℂ (2 * (m + 1)) ⟨Prod.fst, continuous_fst⟩ q
      (mapsTo_preimage _ _) (mapsTo_preimage _ _) _ (mapsTo_preimage (initCoords π) _)).symm
  have d₁ : relativeCohomology.map ℂ ℂ 2 (lastCoord π) (mapsTo_preimage _ _) (complexClass ℂ) =
      relativeCohomology.map ℂ ℂ 2 q (mapsTo_preimage q _)
        (relativeCohomology.map ℂ ℂ 2 ⟨Prod.snd, continuous_snd⟩
          (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℂ)) (complexClass ℂ)) :=
    (relativeCohomology.map_map ℂ ℂ 2 ⟨Prod.snd, continuous_snd⟩ q
      (mapsTo_preimage _ _) (mapsTo_preimage _ _) _ (mapsTo_preimage (lastCoord π) _)).symm
  rw [d₀, d₁]
  refine (congrArg _ hr.symm).trans ?_
  have hq : MapsTo q S (Prod.fst ⁻¹' {0}ᶜ ∪ Prod.snd ⁻¹' {0}ᶜ) := fun v hv =>
    mapsTo_complexSplitLast (m + 1) (hS hv)
  exact (relativeCohomology.map_map ℂ ℂ (2 * (m + 1) + 2) q (ContinuousMap.id V) _ hid _ hq).trans
    (relativeCohomology.map_map ℂ ℂ (2 * (m + 1) + 2) (complexSplitLast (m + 1)) π
      (mapsTo_complexSplitLast (m + 1)) hS _ hq).symm

end Origin

variable [ContinuousConstSMul G Q]

/-- The orbits off the zeros of a function are open. -/
theorem isOpen_image_ne (f : C(Q, ℂ)) : IsOpen (toOrbitSpace K '' {x | f x ≠ 0}) :=
  (isOpenQuotientMap_toOrbitSpace K).isOpenMap _ (isOpen_ne.preimage f.continuous)

/-- The orbits of the points which are not common zeros are open. -/
theorem isOpen_offZeros {ι : Type} (f : ι → C(Q, ℂ)) : IsOpen (offZeros K f) := by
  refine (isOpenQuotientMap_toOrbitSpace K).isOpenMap _ ?_
  rw [ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_ne.preimage (f i).continuous

/-- **The class of the common zeros.**  The product of the Euler classes of the characters comes
from a class relative to the orbits of the points which are not common zeros.  Along a map from a
contractible space it is the pull-back of the class of the origin by the functions. -/
theorem exists_zeroClass : ∀ {m : ℕ} {χ : Fin (m + 1) → K →* ℂˣ} {f : Fin (m + 1) → C(Q, ℂ)}
    (_ : ∀ i (k : K) x, f i (k • x) = (χ i k : ℂ) * f i x) (F : ∀ i, CharacterFrame Q K (χ i))
    (e : Fin (m + 1) → evenRing (OrbitSpace K Q))
    (_ : ∀ i, (e i : ComplexCohomology (OrbitSpace K Q)) = ComplexCohomology.of 2 ((F i).euler ℂ)),
    ∃ τ : relativeCohomology ℂ (OrbitSpace K Q) ℂ (offZeros K f) (2 * (m + 1)),
      ComplexCohomology.of (2 * (m + 1)) (relativeCohomology.forget ℂ _ ℂ _ _ τ) =
        ((∏ i, e i : evenRing (OrbitSpace K Q)) : ComplexCohomology (OrbitSpace K Q)) ∧
      ∀ {V : Type} [TopologicalSpace V] [ContractibleSpace V] (s : C(V, Q))
        (π : C(V, Fin (m + 1) → ℂ)) (_ : ∀ v i, f i (s v) = π v i) {S : Set V}
        (hS : MapsTo ((toOrbitSpace K).comp s) S (offZeros K f))
        (hS' : MapsTo π S ({0}ᶜ : Set (Fin (m + 1) → ℂ))),
        relativeCohomology.map ℂ ℂ (2 * (m + 1)) ((toOrbitSpace K).comp s) hS τ =
          relativeCohomology.map ℂ ℂ (2 * (m + 1)) π hS' (originClass ℂ m)
  | 0, χ, f, hf, F, e, he => by
    have hid : MapsTo (ContinuousMap.id (OrbitSpace K Q)) (offZeros K f)
        (toOrbitSpace K '' {x | f 0 x ≠ 0}) := by
      rintro _ ⟨x, ⟨i, hx⟩, rfl⟩
      exact ⟨x, Fin.eq_zero i ▸ hx, rfl⟩
    refine ⟨relativeCohomology.map ℂ ℂ 2 (ContinuousMap.id _) hid (lineZeroClass (hf 0) (F 0)),
      ?_, fun {V} _ _ s π hπ {S} hS hS' => ?_⟩
    · rw [Fin.prod_univ_one, he, relativeCohomology.forget_map, singularCohomologyB.map_id]
      exact congrArg _ (forget_lineZeroClass (hf 0) (F 0))
    · have h1 : MapsTo ((toOrbitSpace K).comp s) S (toOrbitSpace K '' {x | f 0 x ≠ 0}) :=
        fun v hv => hid (hS hv)
      have h2 : MapsTo ((f 0).comp s) S ({0}ᶜ : Set ℂ) := fun v hv h0 => hS' hv (funext fun i => by
        rw [Fin.eq_zero i, ← hπ]
        exact h0)
      refine (relativeCohomology.map_map ℂ ℂ 2 _ _ hid hS _ h1).trans
        ((map_lineZeroClass (hf 0) (F 0) s h1 h2).trans ?_)
      have h3 : (f 0).comp s = oneCoord.comp π := ContinuousMap.ext fun v => hπ v 0
      have h4 : MapsTo (oneCoord.comp π) S ({0}ᶜ : Set ℂ) := fun v hv => mapsTo_oneCoord (hS' hv)
      rw [relativeCohomology.map_congr ℂ ℂ 2 h2 h4 h3]
      exact (relativeCohomology.map_map ℂ ℂ 2 _ _ mapsTo_oneCoord hS' _ h4).symm
  | m + 1, χ, f, hf, F, e, he => by
    obtain ⟨τ, hτ, hs⟩ := exists_zeroClass (fun i => hf i.castSucc) (fun i => F i.castSucc)
      (fun i => e i.castSucc) fun i => he i.castSucc
    let S₀ : Set (OrbitSpace K Q) := offZeros K fun i : Fin (m + 1) => f i.castSucc
    let S₁ : Set (OrbitSpace K Q) := toOrbitSpace K '' {x | f (Fin.last (m + 1)) x ≠ 0}
    have hS₀ : IsOpen (Subtype.val ⁻¹' S₀ : Set ↥(S₀ ∪ S₁)) :=
      (isOpen_offZeros _).preimage continuous_subtype_val
    have hS₁ : IsOpen (Subtype.val ⁻¹' S₁ : Set ↥(S₀ ∪ S₁)) :=
      (isOpen_image_ne _).preimage continuous_subtype_val
    have hid : MapsTo (ContinuousMap.id (OrbitSpace K Q)) (offZeros K f) (S₀ ∪ S₁) := by
      rintro _ ⟨x, ⟨i, hx⟩, rfl⟩
      induction i using Fin.lastCases with
      | last => exact Or.inr ⟨x, hx, rfl⟩
      | cast i => exact Or.inl ⟨x, ⟨i, hx⟩, rfl⟩
    refine ⟨relativeCohomology.map ℂ ℂ (2 * (m + 1) + 2) (ContinuousMap.id _) hid
      (triadCupProduct (LinearMap.mul ℂ ℂ) hS₀ hS₁ τ (lineZeroClass (hf _) (F _))),
      ?_, fun {V} _ _ s π hπ {S} hS hS' => ?_⟩
    · rw [Fin.prod_univ_castSucc, coe_mul_evenRing, ← hτ, he, ← forget_lineZeroClass (hf _) (F _)]
      refine Eq.trans ?_ (DirectSum.of_mul_of _ _).symm
      refine congrArg (ComplexCohomology.of (2 * (m + 1) + 2))
        (Eq.trans ?_ (forget_triadCupProduct (LinearMap.mul ℂ ℂ) hS₀ hS₁ _ _))
      exact (relativeCohomology.forget_map ℂ _ _ _ _ _).trans
        (LinearMap.congr_fun (singularCohomologyB.map_id ℂ ℂ _) _)
    · let g := (toOrbitSpace K).comp s
      have hg₀ : MapsTo g (initCoords π ⁻¹' {0}ᶜ) S₀ := fun v hv => by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
        exact ⟨s v, ⟨i, (hπ v i.castSucc).trans_ne hi⟩, rfl⟩
      have hg₁ : MapsTo g (lastCoord π ⁻¹' {0}ᶜ) S₁ := fun v hv =>
        ⟨s v, (hπ v _).trans_ne hv, rfl⟩
      have hST : MapsTo (ContinuousMap.id V) S
          (initCoords π ⁻¹' {0}ᶜ ∪ lastCoord π ⁻¹' {0}ᶜ) := fun v hv =>
        mapsTo_complexSplitLast (m + 1) (hS' hv)
      have hgS : MapsTo g S (S₀ ∪ S₁) := fun v hv => hid (hS hv)
      have c₀ := hs s (initCoords π) (fun v i => hπ v i.castSucc) hg₀ (mapsTo_preimage _ _)
      have e₁ : (f (Fin.last (m + 1))).comp s = lastCoord π := ContinuousMap.ext fun v => hπ v _
      have c₁ := map_lineZeroClass (hf (Fin.last (m + 1))) (F _) s hg₁ (e₁ ▸ mapsTo_preimage _ _)
      rw [relativeCohomology.map_congr ℂ ℂ 2 _ (mapsTo_preimage (lastCoord π) _) e₁] at c₁
      rw [← map_originClass_succ π hS' hST, ← c₀, ← c₁, ← map_triadCupProduct (LinearMap.mul ℂ ℂ)
        hS₀ hS₁ (isOpen_initCoords π _) (isOpen_lastCoord π _) g hg₀ hg₁]
      exact (relativeCohomology.map_map ℂ ℂ (2 * (m + 1) + 2) (ContinuousMap.id _) g hid hS _
        hgS).trans (relativeCohomology.map_map ℂ ℂ (2 * (m + 1) + 2) g (ContinuousMap.id V)
          (hg₀.union_union hg₁) hST _ hgS).symm

end GromovWitten
