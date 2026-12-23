/-
Projective varieties are images of smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.TorusVariety
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Locus
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Crossing
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.FirstStage

/-!
# Weak resolution of singularities

Every projective variety is the image of a smooth projective variety under a regular map.  The cone
over it is the set of zeros of the first stage of weak resolution, hence covered by finitely many
torus varieties.  Further blow-ups make the preimage of a closed set a divisor with normal
crossings, and these torus varieties are covered by smooth projective varieties.

## Main results

* `FurtherNotions.WeightFiltration.exists_smoothCover_crossing`: weak resolution of singularities, with
  normal crossings over a closed set.
* `FurtherNotions.WeightFiltration.exists_smoothCover`: weak resolution of singularities.
* `FurtherNotions.WeightFiltration.IsClosedLocus.exists_cover_crossing`: the same for a closed set of
  families of points.
-/

open Module Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ} {T Z : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- Multiples of homogeneous coordinates are homogeneous coordinates. -/
theorem smul_mem_segreCone {x : (Fin a → Fin n) × (Fin b → Fin n) → ℂ}
    (hx : x ∈ segreCone (Pi.basisFun ℂ (Fin n)) T) (c : ℂˣ) :
    (c : ℂ) • x ∈ segreCone (Pi.basisFun ℂ (Fin n)) T := by
  obtain ⟨W, hW, φ, ψ, hφ, hψ, u, hu⟩ := hx
  exact ⟨W, hW, φ, ψ, hφ, hψ, c * u, fun K => by
    rw [Pi.smul_apply, hu, smul_eq_mul, Units.val_mul, mul_assoc]⟩

/-- The cone over a projective variety is covered by finitely many stages of weak resolution. -/
theorem exists_stages (hT : IsZariskiClosedPair T) :
    ∃ (d : ℕ) (L : List (Stage ((Fin a → Fin n) × (Fin b → Fin n)) d)),
      segreCone (Pi.basisFun ℂ (Fin n)) T = {x | ∃ Y ∈ L, x ∈ Y.pointImage} := by
  have h0 : (0 : (Fin a → Fin n) × (Fin b → Fin n) → ℂ) ∉ segreCone (Pi.basisFun ℂ (Fin n)) T :=
    fun h => by
      obtain ⟨I, J, hIJ⟩ := exists_ne_zero_of_mem_segreCone h
      exact hIJ rfl
  obtain hκ | hκ := isEmpty_or_nonempty ((Fin a → Fin n) × (Fin b → Fin n))
  · refine ⟨0, [], ?_⟩
    simpa using eq_empty_of_forall_notMem fun x hx => h0 (by rwa [Subsingleton.elim 0 x])
  obtain ⟨X, hX⟩ := exists_stage (isZariskiClosed_insert_segreCone _ hT) (by
    rintro x (rfl | hx) c
    · exact Or.inl (smul_zero _)
    · exact Or.inr (smul_mem_segreCone hx c))
  rw [insert_sdiff_self_of_notMem h0] at hX
  exact ⟨_, hX ▸ X.exists_cover⟩

/-- **Weak resolution of singularities with normal crossings**: outside a closed set `Z` a
projective variety in a coordinate space is covered by a smooth projective variety over it, in which
the preimage of `Z` is a divisor with normal crossings. -/
theorem exists_smoothCover_crossing (hT : IsZariskiClosedPair T) (hZ : IsZariskiClosedPair Z) :
    ∃ (S : SmoothProjectiveVariety) (g : S.points → T), IsRegularPairMap _ _ g ∧ Continuous g ∧
      (∀ t : T, t.1 ∉ Z → t ∈ range g) ∧
      ∀ A ∈ coframeSpace S.points, IsCrossingAt (coframeSpace S.points)
        (coframeSpace {W | ∃ h : W ∈ S.points, (g ⟨W, h⟩).1 ∈ Z}) A := by
  let e := Pi.basisFun ℂ (Fin n)
  obtain ⟨d, L, hL⟩ := exists_stages hT
  have hC : ∀ Y ∈ L, ∃ C : ConeCover T Z, ∀ t ∉ Z, ∀ x ∈ Y.pointImage, x ∈ segreCone e {t} →
      ∃ w ∈ C.carrier, C.IsOver w t := fun Y hY => by
    obtain ⟨X₀, hX₀, h₀⟩ := Y.exists_hasMirrors (isZariskiClosed_insert_segreCone e hZ)
      fun x => smul_mem_segreCone
    obtain ⟨X, R, h, hX, hsub, hsup⟩ := h₀.exists_principal
    rw [hX₀] at hsub hsup
    obtain ⟨C, hC⟩ := X.toTorusVariety.exists_coneCover (T := T) (fun x hx => by
      rw [X.image_toTorusVariety] at hx
      exact hL ▸ ⟨Y, hY, hsub hx⟩) (h.exists_isTransverseAt hX)
    refine ⟨C, fun t ht x hx hxt => hC t x ?_ hxt⟩
    rw [X.image_toTorusVariety]
    exact hsup ⟨hx, fun h => ht ((mem_insert_segreCone_iff hxt).1 (Or.inr h))⟩
  choose C hC using fun l : Fin L.length => hC _ (L.get_mem l)
  obtain ⟨D, hD⟩ := ConeCover.exists_sum C
  obtain ⟨S, g, hg, hgc, hgD, hgZ⟩ := D.exists_smoothProjectiveVariety
  refine ⟨S, g, hg, hgc, fun t ht => ?_, hgZ⟩
  obtain ⟨φ, hφ⟩ := exists_isCoframe t.1.1
  obtain ⟨ψ, hψ⟩ := exists_isCoframe t.1.2
  obtain ⟨x, hxt, hx⟩ : ∃ x, x ∈ segreCone e {t.1} ∧ x ∈ segreCone e T :=
    ⟨_, ⟨t, rfl, φ, ψ, hφ, hψ, 1, fun K => rfl⟩, t, t.2, φ, ψ, hφ, hψ, 1, fun K => rfl⟩
  rw [hL] at hx
  obtain ⟨Y, hY, hx⟩ := hx
  obtain ⟨l, rfl⟩ := List.get_of_mem hY
  obtain ⟨w, hw, hwt⟩ := hC l t ht x hx hxt
  obtain ⟨y, hy, hyt⟩ := hD l w hw t hwt
  exact hgD t y hy hyt

/-- A projective variety in a coordinate space is the image of a smooth projective variety. -/
theorem exists_smoothCover_coordinates (hT : IsZariskiClosedPair T) :
    ∃ (S : SmoothProjectiveVariety) (g : S.points → T),
      IsRegularPairMap _ _ g ∧ Function.Surjective g := by
  obtain ⟨S, g, hg, -, hgT, -⟩ :=
    exists_smoothCover_crossing hT (Z := ∅) ⟨{1}, fun W φ ψ _ _ => by simp⟩
  exact ⟨S, g, hg, fun t => hgT t (notMem_empty _)⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A basis identifies the Grassmannians of `V` with those of the coordinate space, as spaces. -/
theorem exists_homeomorph_coordinates (B : Basis (Fin n) ℂ V) (c : ℕ) :
    ∃ e : Grassmannian ℂ (Fin n → ℂ) c ≃ₜ Grassmannian ℂ V c,
      ∀ W, (e W).toSubmodule = W.toSubmodule.comap B.equivFun.toLinearMap := by
  obtain ⟨e₁, h₁⟩ := exists_homeomorph_projectors B c
  obtain ⟨e₂, h₂⟩ := exists_homeomorph_projectors (Pi.basisFun ℂ (Fin n)) c
  refine ⟨e₂.trans e₁.symm, fun W => Submodule.ext fun x => ?_⟩
  have h := (h₁ (e₁.symm (e₂ W))).2.2 x
  rw [e₁.apply_symm_apply] at h
  exact h.trans ((h₂ W).2.2 (B.equivFun x)).symm

/-- **Weak resolution of singularities**: every projective variety is the image of a smooth
projective variety under a regular map. -/
theorem exists_smoothCover [FiniteDimensional ℂ V]
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z) :
    ∃ (S : SmoothProjectiveVariety) (g : S.points → Z),
      IsRegularPairMap _ _ g ∧ Continuous g ∧ Function.Surjective g := by
  obtain ⟨e₁, h₁⟩ := exists_homeomorph_coordinates (finBasis ℂ V) a
  obtain ⟨e₂, h₂⟩ := exists_homeomorph_coordinates (finBasis ℂ V) b
  let e := e₁.prodCongr e₂
  have he : IsRegularPairMap univ univ fun W => ⟨e W.1, mem_univ _⟩ :=
    isRegularPairMap_of_comap _ (finBasis ℂ V).equivFun.toLinearMap (fun W => h₁ W.1.1)
      fun W => h₂ W.1.2
  have hZ' := isZariskiClosedPair_preimage he isZariskiClosedPair_univ hZ
  obtain ⟨S, g, hg, hsurj⟩ := exists_smoothCover_coordinates hZ'
  have hq : IsRegularPairMap _ Z fun y => ⟨e (g y).1, (g y).2.2⟩ := isRegularPairMap_comp
    (h := fun W : {W | ∃ h : W ∈ univ, e W ∈ Z} => (⟨e W.1, W.2.2⟩ : Z))
    (isRegularPairMap_of_comap _ (finBasis ℂ V).equivFun.toLinearMap (fun W => h₁ W.1.1)
      fun W => h₂ W.1.2) hg
  refine ⟨S, _, hq, (e.continuous.comp (continuous_subtype_val.comp
    (FurtherTheory.continuous_of_isRegularPairMap hg))).subtype_mk _, fun z => ?_⟩
  obtain ⟨y, hy⟩ := hsurj ⟨e.symm z.1, mem_univ _, by simp⟩
  exact ⟨y, Subtype.ext (by simp [hy])⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → SmoothProjectiveVariety}
  {R E : Set (∀ i, (X i).points)}

/-- Outside of a closed set `E` of families of points, a closed set `R` is covered by a smooth
projective variety over it, in which the preimage of `E` is a divisor with normal crossings. -/
theorem IsClosedLocus.exists_cover_crossing (hR : IsClosedLocus X R) (hE : IsClosedLocus X E) :
    ∃ (S : SmoothProjectiveVariety) (π : ∀ i, S.points → (X i).points),
      (∀ i, IsRegularPairMap _ _ (π i)) ∧ (∀ i, Continuous (π i)) ∧
      (∀ s, (fun i => π i s) ∈ R) ∧ R \ E ⊆ range (fun s i => π i s) ∧
      ∀ A ∈ coframeSpace S.points, IsCrossingAt (coframeSpace S.points)
        (coframeSpace (Subtype.val '' {s | (fun i => π i s) ∈ E})) A := by
  let B := coordinateEquiv fun i => (X i).dim
  obtain ⟨S, g, hg, -, hsurj, hcross⟩ := exists_smoothCover_crossing hR hE
  have hsub : familyPoint X '' R ⊆ range (productPair B fun i => (X i).points) :=
    image_subset_range _ _
  have hreg : ∀ i, IsRegularPairMap S.points (X i).points fun s =>
      factor B (fun i => (X i).points) (inclusion hsub (g s)) i := fun i =>
    isRegularPairMap_comp (isRegularPairMap_factor B (fun i => (X i).points) i)
      (isRegularPairMap_comp (isRegularPairMap_inclusion hsub) hg)
  have hfac : ∀ s, familyPoint X (factor B (fun i => (X i).points) (inclusion hsub (g s))) =
      (g s).1 := fun s => productPair_factor B _ _
  have hinj : Function.Injective (familyPoint X) := productPair_injective B _
  have hmem : ∀ {C : Set (∀ i, (X i).points)} s, (g s).1 ∈ familyPoint X '' C ↔
      factor B (fun i => (X i).points) (inclusion hsub (g s)) ∈ C := fun s => by
    rw [← hfac, hinj.mem_set_image]
  refine ⟨S, _, hreg, fun i => FurtherTheory.continuous_of_isRegularPairMap (hreg i),
    fun s => (hmem s).1 (g s).2, fun x hx => ?_, fun A hA => ?_⟩
  · obtain ⟨s, hs⟩ := hsurj ⟨familyPoint X x, x, hx.1, rfl⟩ fun h => hx.2 (hinj.mem_set_image.1 h)
    exact ⟨s, hinj ((hfac s).trans (congrArg Subtype.val hs))⟩
  · convert hcross A hA using 3
    ext W
    exact ⟨fun ⟨s, hs, hsW⟩ => hsW ▸ ⟨s.2, (hmem s).2 hs⟩,
      fun ⟨h, hW⟩ => ⟨⟨W, h⟩, (hmem _).1 hW, rfl⟩⟩

/-- A closed set of families of points is the image of a smooth projective variety. -/
theorem IsClosedLocus.exists_cover (hR : IsClosedLocus X R) :
    ∃ (S : SmoothProjectiveVariety) (π : ∀ i, S.points → (X i).points),
      (∀ i, IsRegularPairMap _ _ (π i)) ∧ (∀ i, Continuous (π i)) ∧
        range (fun s i => π i s) = R := by
  obtain ⟨S, π, hπ, hc, hR, hsurj, -⟩ := hR.exists_cover_crossing (E := ∅) (by
    rw [IsClosedLocus, image_empty]
    exact ⟨{1}, fun W φ ψ _ _ => by simp⟩)
  exact ⟨S, π, hπ, hc, (range_subset_iff.2 hR).antisymm (by rwa [sdiff_empty] at hsurj)⟩

end FurtherNotions.WeightFiltration
