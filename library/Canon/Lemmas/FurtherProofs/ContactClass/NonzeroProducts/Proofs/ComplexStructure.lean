/-
Products that are not zero do not depend on the complex structure of the surface.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.NearbyDiscs
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ReadFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledMulti

/-!
# Products that are not zero on marked surfaces

Whether three families of circles of an admissible multi-diagram have a product of classes that is
not zero does not depend on the complex structure of the surface: along a smooth curve of complex
structures the numbers of discs and triangles that avoid the basepoint are locally constant for
suitable regular paths and families, and any of them decide.

## Main results

* `FurtherProofs.ContactClass.IsNonzeroProduct.carried`: the same entries.
* `FurtherProofs.ContactClass.hasNonzeroProduct_markedMulti_iff`: marked surfaces.
-/

open scoped Manifold ContDiff Topology ENNReal TensorProduct
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.SymFamily FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {i j l : Fin N}

section Carried

/-- A linear map with the entries of another one is that map, carried along. -/
theorem domLCongr_apply_of_entries {A B A' B' : Type*} (e : A ≃ A') (f : B ≃ B')
    {T : (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    {T' : (A' →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (h : ∀ x y, T' (Finsupp.single (e x) 1) (f y) = T (Finsupp.single x 1) y) (v : A →₀ ZMod 2) :
    T' (Finsupp.domLCongr (R := ZMod 2) e v) = Finsupp.domLCongr (R := ZMod 2) f (T v) := by
  have key : T' ∘ₗ (Finsupp.domLCongr (R := ZMod 2) e).toLinearMap =
      (Finsupp.domLCongr (R := ZMod 2) f).toLinearMap ∘ₗ T := by
    ext x y
    obtain ⟨y, rfl⟩ := f.surjective y
    simpa using h x y
  exact LinearMap.congr_fun key v

/-- A bilinear map with the entries of another one is that map, carried along. -/
theorem domLCongr_tmul_of_entries {A B C A' B' C' : Type*} (e : A ≃ A') (f : B ≃ B') (g : C ≃ C')
    {T : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)}
    {T' : (A' →₀ ZMod 2) ⊗[ZMod 2] (B' →₀ ZMod 2) →ₗ[ZMod 2] (C' →₀ ZMod 2)}
    (h : ∀ x y v, T' (Finsupp.single (e x) 1 ⊗ₜ Finsupp.single (f y) 1) (g v) =
      T (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v) (s : A →₀ ZMod 2) (t : B →₀ ZMod 2) :
    T' (Finsupp.domLCongr (R := ZMod 2) e s ⊗ₜ Finsupp.domLCongr (R := ZMod 2) f t) =
      Finsupp.domLCongr (R := ZMod 2) g (T (s ⊗ₜ t)) := by
  have key : T' ∘ₗ TensorProduct.map (Finsupp.domLCongr (R := ZMod 2) e).toLinearMap
      (Finsupp.domLCongr (R := ZMod 2) f).toLinearMap =
        (Finsupp.domLCongr (R := ZMod 2) g).toLinearMap ∘ₗ T := tensor_ext fun x y v => by
    obtain ⟨v, rfl⟩ := g.surjective v
    simpa using h x y v
  exact LinearMap.congr_fun key (s ⊗ₜ t)

variable {N' : ℕ} {i' j' l' : Fin N'} {D : MultiDiagram N} {D' : MultiDiagram N'} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hij' : i' ≠ j'} {hjl' : j' ≠ l'} {hil' : i' ≠ l'} {P Q R : D.PathOn}
  {K : D.FamilyOn} {P' Q' R' : D'.PathOn} {K' : D'.FamilyOn}

/-- **Products with the same entries**, for generators that correspond. -/
theorem IsNonzeroProduct.carried (e₀ : D.Generator i j ≃ D'.Generator i' j')
    (e₁ : D.Generator j l ≃ D'.Generator j' l') (e₂ : D.Generator i l ≃ D'.Generator i' l')
    (h₀ : ∀ x y, (D'.pair i' j' hij').hatDifferential P' (Finsupp.single (e₀ x) 1) (e₀ y) =
      (D.pair i j hij).hatDifferential P (Finsupp.single x 1) y)
    (h₁ : ∀ x y, (D'.pair j' l' hjl').hatDifferential Q' (Finsupp.single (e₁ x) 1) (e₁ y) =
      (D.pair j l hjl).hatDifferential Q (Finsupp.single x 1) y)
    (h₂ : ∀ x y, (D'.pair i' l' hil').hatDifferential R' (Finsupp.single (e₂ x) 1) (e₂ y) =
      (D.pair i l hil).hatDifferential R (Finsupp.single x 1) y)
    (hK : ∀ x y v, triangleMap (range ∘ D'.curve i') (range ∘ D'.curve j') (range ∘ D'.curve l')
        D'.w K' (Finsupp.single (e₀ x) 1 ⊗ₜ Finsupp.single (e₁ y) 1) (e₂ v) =
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v)
    {S : Set (D.Generator i j)} {S' : Set (D'.Generator i' j')} (hS : MapsTo e₀ S S')
    (h : IsNonzeroProduct hij hjl hil P Q R K S) :
    IsNonzeroProduct hij' hjl' hil' P' Q' R' K' S' := by
  obtain ⟨x, z, hxS, hx, hz, hxz⟩ := h
  refine ⟨Finsupp.domLCongr (R := ZMod 2) e₀ x, Finsupp.domLCongr (R := ZMod 2) e₁ z,
    fun y hy => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := e₀.surjective y
    refine hS (hxS ?_)
    simpa using hy
  · rw [domLCongr_apply_of_entries e₀ e₀ h₀, hx, map_zero]
  · rw [domLCongr_apply_of_entries e₁ e₁ h₁, hz, map_zero]
  · rw [domLCongr_tmul_of_entries e₀ e₁ e₂ hK]
    rintro ⟨u, hu⟩
    obtain ⟨u, rfl⟩ := (Finsupp.domLCongr (R := ZMod 2) e₂).surjective u
    rw [domLCongr_apply_of_entries e₂ e₂ h₂] at hu
    exact hxz ⟨u, (Finsupp.domLCongr (R := ZMod 2) e₂).injective hu⟩

end Carried

variable {M : MultiDiagram N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

/-- Products on two marked surfaces with as many discs and triangles that avoid the basepoint. -/
theorem IsNonzeroProduct.marked (hk : M.k = 1) {X Y : MarkedSurface M.Surface}
    {P Q R : MarkedPath X} {K : (markedMulti M X).FamilyOn} {P' Q' R' : MarkedPath Y}
    {K' : (markedMulti M Y).FamilyOn}
    (h₀ : ∀ (x y : M.Generator i j) (m : Fin M.k),
      discs (D := markedMulti M Y) m P' (markedPoint M Y i j x) (markedPoint M Y i j y) 0 =
        discs (D := markedMulti M X) m P (markedPoint M X i j x) (markedPoint M X i j y) 0)
    (h₁ : ∀ (x y : M.Generator j l) (m : Fin M.k),
      discs (D := markedMulti M Y) m Q' (markedPoint M Y j l x) (markedPoint M Y j l y) 0 =
        discs (D := markedMulti M X) m Q (markedPoint M X j l x) (markedPoint M X j l y) 0)
    (h₂ : ∀ (x y : M.Generator i l) (m : Fin M.k),
      discs (D := markedMulti M Y) m R' (markedPoint M Y i l x) (markedPoint M Y i l y) 0 =
        discs (D := markedMulti M X) m R (markedPoint M X i l x) (markedPoint M X i l y) 0)
    (hK : ∀ (m : Fin M.k) (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l),
      triangles (D := markedMulti M Y) m K' (markedPoint M Y i j x) (markedPoint M Y j l y)
          (markedPoint M Y i l v) 0 =
        triangles (D := markedMulti M X) m K (markedPoint M X i j x) (markedPoint M X j l y)
          (markedPoint M X i l v) 0) {S : Set (M.Generator i j)}
    (h : IsNonzeroProduct (D := markedMulti M X) hij hjl hil P Q R K (markedPoint M X i j '' S)) :
    IsNonzeroProduct (D := markedMulti M Y) hij hjl hil P' Q' R' K' (markedPoint M Y i j '' S) := by
  have : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m : Fin M.k := ⟨0, by rw [hk]; exact one_pos⟩
  have hd : ∀ {a b : Fin N} (hab : a ≠ b) {A : MarkedPath X} {A' : MarkedPath Y},
      (∀ x y : M.Generator a b, discs (D := markedMulti M Y) m A' (markedPoint M Y a b x)
        (markedPoint M Y a b y) 0 = discs (D := markedMulti M X) m A (markedPoint M X a b x)
          (markedPoint M X a b y) 0) → ∀ x y : (markedMulti M X).Generator a b,
      ((markedMulti M Y).pair a b hab).hatDifferential A'
          (Finsupp.single ((markedPoint M X a b).symm.trans (markedPoint M Y a b) x) 1)
          ((markedPoint M X a b).symm.trans (markedPoint M Y a b) y) =
        ((markedMulti M X).pair a b hab).hatDifferential A (Finsupp.single x 1) y := by
    intro a b hab A A' h x y
    obtain ⟨x, rfl⟩ := (markedPoint M X a b).surjective x
    obtain ⟨y, rfl⟩ := (markedPoint M X a b).surjective y
    have := ((markedMulti M X).pair a b hab).finite_generator
    have := ((markedMulti M Y).pair a b hab).finite_generator
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (MinusTriangle.levelCount_zero (markedMulti M Y).w m A' _ _).trans
      ((h x y).trans (MinusTriangle.levelCount_zero (markedMulti M X).w m A _ _).symm)
  refine h.carried ((markedPoint M X i j).symm.trans (markedPoint M Y i j))
    ((markedPoint M X j l).symm.trans (markedPoint M Y j l))
    ((markedPoint M X i l).symm.trans (markedPoint M Y i l)) (hd hij fun x y => h₀ x y m)
    (hd hjl fun x y => h₁ x y m) (hd hil fun x y => h₂ x y m) (fun x y v => ?_) ?_
  · obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective x
    obtain ⟨y, rfl⟩ := (markedPoint M X j l).surjective y
    obtain ⟨v, rfl⟩ := (markedPoint M X i l).surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (triangleMap_single_apply (D := markedMulti M Y) hk m hil K' _ _ _).trans
      ((hK m x y v).trans (triangleMap_single_apply (D := markedMulti M X) hk m hil K _ _ _).symm)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩

/-- Admissible multi-diagrams are admissible on marked surfaces. -/
theorem isAdmissible_markedMulti (hM : M.IsAdmissible) (X : MarkedSurface M.Surface) :
    (markedMulti M X).IsAdmissible :=
  isAdmissible_of_marked (M := markedMulti M X)
    ⟨M.Surface, X.map.symm, MOV.isOrientationPreservingOn_symm X.isOrientationPreservingOn⟩
    ((markedMulti_pulledMulti M X.map.symm
      (MOV.isOrientationPreservingOn_symm X.isOrientationPreservingOn)).symm ▸ hM)

/-- Sets of generators that are closed under classes are so on marked surfaces. -/
theorem isClassClosed_image_markedPoint {S : Set (M.Generator i j)}
    (hS : IsClassClosed (M.pair i j hij) S) (X : MarkedSurface M.Surface) :
    IsClassClosed ((markedMulti M X).pair i j hij) (markedPoint M X i j '' S) := by
  rintro x y ⟨φ⟩
  obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective x
  obtain ⟨y, rfl⟩ := (markedPoint M X i j).surjective y
  rw [(markedPoint M X i j).injective.mem_set_image, (markedPoint M X i j).injective.mem_set_image]
  exact hS x y ⟨((M.pair i j hij).pushClass X.map X.isOrientationPreservingOn x.1 y.1).symm φ⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Nearby complex structures** have a product that is not zero when the given one has. -/
theorem eventually_hasNonzeroProduct_iff (hk : M.k = 1) (hM : M.IsAdmissible) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {c : ℝ → MarkedSurface M.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map) {S : Set (M.Generator i j)}
    (hS : IsClassClosed (M.pair i j hij) S) :
    ∀ᶠ t in 𝓝 0, (HasNonzeroProduct (markedMulti M (c t)) i j l (markedPoint M (c t) i j '' S) ↔
      HasNonzeroProduct (markedMulti M (c 0)) i j l (markedPoint M (c 0) i j '' S)) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨Δ⟩ := M.nonempty_multiAnalyticData
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := Δ) hc
  have hM' := fun t => isAdmissible_markedMulti hM (c t)
  have hS' := fun t => isClassClosed_image_markedPoint hS (c t)
  obtain ⟨P₀, hP₀⟩ := exists_regularPath (markedMultiData (c 0) Δ) hij
  obtain ⟨Q₀, hQ₀⟩ := exists_regularPath (markedMultiData (c 0) Δ) hjl
  obtain ⟨R₀, hR₀⟩ := exists_regularPath (markedMultiData (c 0) Δ) hil
  obtain ⟨K₀, hK₀⟩ := IsBlock.exists_isFamilyOver (markedMultiData (c 0) Δ) hij hjl hil hP₀ hQ₀ hR₀
  obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, hT⟩ :=
    exists_nhds_hatTriangles T hij hjl hil hk (hM' 0) hP₀ hQ₀ hR₀ hK₀
  obtain ⟨U₀, hU₀, h₀⟩ := exists_nhds_hatDiscs T hij hk ((hM' 0).pair hij) hp hp' hP₀.path
    hP₀.isMinusRegular.isHatRegular
  obtain ⟨U₁, hU₁, h₁⟩ := exists_nhds_hatDiscs T hjl hk ((hM' 0).pair hjl) hp hp' hQ₀.path
    hQ₀.isMinusRegular.isHatRegular
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_hatDiscs T hil hk ((hM' 0).pair hil) hp hp' hR₀.path
    hR₀.isMinusRegular.isHatRegular
  suffices h : ∀ᶠ a in 𝓝 0, (HasNonzeroProduct (markedMulti M (c (T.time a))) i j l
      (markedPoint M (c (T.time a)) i j '' S) ↔
        HasNonzeroProduct (markedMulti M (c 0)) i j l (markedPoint M (c 0) i j '' S)) by
    filter_upwards [h, T.time_eq] with a h e
    rwa [e] at h
  filter_upwards [hT, h₀, h₁, h₂,
    T.eventually_exists_isRegularPath hc hij hp hp' hP₀.path (inter_mem hO₀ hU₀),
    T.eventually_exists_isRegularPath hc hjl hp hp' hQ₀.path (inter_mem hO₁ hU₁),
    T.eventually_exists_isRegularPath hc hil hp hp' hR₀.path (inter_mem hO₂ hU₂)]
    with a hT h₀ h₁ h₂ ⟨P, hP, hPO, hPU⟩ ⟨Q, hQ, hQO, hQU⟩ ⟨R, hR, hRO, hRU⟩
  obtain ⟨K, hK, hKc⟩ := hT P Q R hP hQ hR hPO hQO hRO
  have h₀ := h₀ P hP.path hPU
  have h₁ := h₁ Q hQ.path hQU
  have h₂ := h₂ R hR.path hRU
  constructor <;> intro h
  · have h' := HasNonzeroProduct.isNonzeroProduct (D := markedMulti M (c (T.time a))) hk (hM' _)
      (hS' _) h hP hQ hR hK
    exact ⟨hij, hjl, hil, _, P₀, Q₀, R₀, K₀, hP₀, hQ₀, hR₀, hK₀,
      h'.marked hk (fun x y m => (h₀ x y m).symm) (fun x y m => (h₁ x y m).symm)
        (fun x y m => (h₂ x y m).symm) fun m x y v => (hKc m x y v).symm⟩
  · have h' := HasNonzeroProduct.isNonzeroProduct (D := markedMulti M (c 0)) hk (hM' 0) (hS' 0) h
      hP₀ hQ₀ hR₀ hK₀
    exact ⟨hij, hjl, hil, _, P, Q, R, K, hP, hQ, hR, hK, h'.marked hk h₀ h₁ h₂ hKc⟩

/-- **Products that are not zero do not depend on the complex structure** of the surface. -/
theorem hasNonzeroProduct_markedMulti_iff (hk : M.k = 1) (hM : M.IsAdmissible) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (X : MarkedSurface M.Surface) {S : Set (M.Generator i j)}
    (hS : IsClassClosed (M.pair i j hij) S) :
    HasNonzeroProduct (markedMulti M X) i j l (markedPoint M X i j '' S) ↔
      HasNonzeroProduct M i j l S := by
  let V : MarkedSurface M.Surface → Prop := fun Z =>
    HasNonzeroProduct (markedMulti M Z) i j l (markedPoint M Z i j '' S)
  have hc : IsSurfaceFamily univ fun t => (X.cone t).map :=
    (MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => X) (X.isSurfaceFamily_const univ)).comp
      (c := fun t : ℝ => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ => ⟨mem_univ _, mem_univ _⟩
  have hloc : IsLocallyConstant fun t => V (X.cone t) :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun t₀ => by
      have h : ∀ᶠ t in 𝓝 0, (V (X.cone (t₀ + t)) ↔ V (X.cone (t₀ + 0))) :=
        eventually_hasNonzeroProduct_iff hk hM hij hjl hil (c := fun t => X.cone (t₀ + t))
          (hc.comp (c := fun t => t₀ + t) (contDiff_const.add contDiff_id).contDiffOn
            fun _ _ => mem_univ _) hS
      have ht : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
      filter_upwards [ht.eventually h] with t ht
      rw [add_sub_cancel, add_zero] at ht
      exact propext ht
  have h01 : V (X.cone 1) = V (X.cone 0) := hloc.apply_eq_of_preconnectedSpace 1 0
  rw [X.cone_one, X.cone_zero] at h01
  have hid : ∀ y : SymmetricProductSpace M.Surface M.d,
      symmetricHomeomorph (MarkedSurface.refl M.Surface).map y = y := fun y => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact symmetricMap_mk _ p
  have hS' : (markedPoint M (MarkedSurface.refl M.Surface) i j '' S : Set (M.Generator i j)) = S :=
    (image_congr fun x _ => show (_ : M.Generator i j) = x from Subtype.ext (hid x.1)).trans
      (image_id' S)
  exact (iff_of_eq h01).trans (iff_of_eq (congrArg (HasNonzeroProduct M i j l) hS'))

end FurtherProofs.ContactClass

end
