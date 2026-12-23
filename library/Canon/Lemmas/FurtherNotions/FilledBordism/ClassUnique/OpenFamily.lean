import Canon.Lemmas.FurtherNotions.FilledBordism.FamilyStructure
import Canon.Lemmas.FurtherNotions.SingularManifold.Param

/-!
# Families of bordisms given by a manifold that need not be compact

## Main results

* `FurtherNotions.isEmbedding_familyPoint`: a family of injective maps, proper over the boxes, is an
  embedding.
* `FurtherNotions.exists_pBordSimplex_of_isEmbedding`: a family of embeddings of a manifold, closed in
  the boxes, is a family of bordisms.
-/

open Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {r n l : ℕ} {M : Type} [TopologicalSpace M]

/-- A continuous family of injective maps to the boxes is an embedding with closed image when the
parts over compact sets are compact. -/
theorem isEmbedding_familyPoint {K : Fin n → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hJ : Continuous fun q : (Fin l → ℝ) × M => J q.1 q.2) (hinj : ∀ t, Injective (J t))
    (hbox : ∀ q, (familyPoint J q).2 ∈ boxFamily I)
    (hc : ∀ C ⊆ boxFamily I, IsCompact C → IsCompact {q | (familyPoint J q).2 ∈ C}) :
    IsEmbedding (familyPoint J) ∧ ∀ y ∈ closure (range (familyPoint J)), y.2 ∈ boxFamily I →
      y ∈ range (familyPoint J) := by
  have hpt : Continuous (familyPoint J) :=
    (continuous_fst.comp hJ).prodMk ((continuous_snd.comp hJ).prodMk
      ((contDiff_timePoint.continuous.comp continuous_fst).subtype_mk _))
  have hpi : Injective (familyPoint J) := fun q q' h => by
    have h₁ : q.1 = q'.1 := funext fun i => congrArg (fun y : Total r n l => y.2.2.1 i.succ) h
    have h₂ : J q.1 q.2 = J q'.1 q'.2 := Prod.ext (congrArg (fun y : Total r n l => y.1) h)
      (congrArg (fun y : Total r n l => y.2.1) h)
    exact Prod.ext h₁ (hinj _ (h₂.trans (by rw [h₁])))
  have : LocallyCompactSpace (ExtSimplex l) := (isClosed_eq (continuous_finsetSum _ fun i _ =>
    continuous_apply i) continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let B : Set (Total r n l) := {y | y.2 ∈ boxFamily I}
  have hB : IsOpen B := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
    exact (Set.ext hW : Total.toAmbient ⁻¹' W = B) ▸
      hWo.preimage Total.isInducing_toAmbient.continuous
  have := hB.locallyCompactSpace
  let e : (Fin l → ℝ) × M → B := fun q => ⟨familyPoint J q, hbox q⟩
  have he : IsProperMap e := isProperMap_iff_isCompact_preimage.2 ⟨hpt.subtype_mk _, fun C hC => by
    refine (hc (Prod.snd '' (Subtype.val '' C)) ?_ ((hC.image continuous_subtype_val).image
      continuous_snd)).of_isClosed_subset (hC.isClosed.preimage (hpt.subtype_mk _)) fun q hq =>
        ⟨_, ⟨_, hq, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    exact y.2⟩
  have hemb : IsClosedEmbedding e := .of_continuous_injective_isClosedMap (hpt.subtype_mk _)
    (fun q q' h => hpi (congrArg Subtype.val h)) he.isClosedMap
  refine ⟨IsEmbedding.subtypeVal.comp hemb.isEmbedding, fun y hy hyI => ?_⟩
  have h₁ : (⟨y, hyI⟩ : B) ∈ closure (range e) := closure_subtype.2 (by rwa [← range_comp])
  rw [hemb.isClosed_range.closure_eq] at h₁
  obtain ⟨q, hq⟩ := h₁
  exact ⟨q, congrArg Subtype.val hq⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **A family of bordisms.**  A smooth family of embeddings of a manifold in the boxes is a family
of bordisms when its points are closed in the boxes and it is submersive at the cuts.  Its vertical
tangent spaces are the images of those of the manifold. -/
theorem exists_pBordSimplex_of_isEmbedding {K : Fin n → ℕ} (I : ∀ i, IntSimplex (K i) l)
    {J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hemb : IsEmbedding (familyPoint J)) (hbox : ∀ q, (familyPoint J q).2 ∈ boxFamily I)
    (hcl : ∀ y ∈ closure (range (familyPoint J)), y.2 ∈ boxFamily I → y ∈ range (familyPoint J))
    (hd : ∀ t x, Injective (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × M => (J q.1 q.2).1))
    (hcut : ∀ t x i j, (I i).a j (timePoint t) ≤ (J t x).2 i →
      (J t x).2 i ≤ (I i).b j (timePoint t) →
        ∀ w : Fin n → ℝ, ∃ v : TangentSpace (𝓡 n) x, ∀ i', i ≤ i' →
          (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x v).2 i' = w i') :
    ∃ τ : PBordSimplex r n n K l, τ.I = I ∧ τ.M = range (familyPoint J) ∧
      ∀ q, verticalSpace τ.M (familyPoint J q) = LinearMap.range
        (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1) q.2).toLinearMap := by
  let V := (Fin r → ℝ) × (Fin n → ℝ)
  let B := (Fin l → ℝ) × EuclideanSpace ℝ (Fin n)
  -- the map to the ambient space
  let e : (Fin l → ℝ) × M → HigherBord.Ambient r n l := fun p => (familyPoint J p).toAmbient
  let T : (Fin l → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons (-∑ i, ContinuousLinearMap.proj i) ContinuousLinearMap.proj)
  let Λ : V × (Fin l → ℝ) →L[ℝ] HigherBord.Ambient r n l :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (T.comp (ContinuousLinearMap.snd ℝ _ _)))
  have hT0 (a : Fin l → ℝ) : T a 0 = -∑ i, a i := by simp [T]
  have hTs (a : Fin l → ℝ) (i : Fin l) : T a i.succ = a i := by simp [T]
  have heΛ (p : (Fin l → ℝ) × M) :
      e p = (0, 0, (timePoint (0 : Fin l → ℝ)).1) + Λ (J p.1 p.2, p.1) := by
    refine Prod.ext (zero_add _).symm
      (Prod.ext (zero_add _).symm (funext (Fin.cases ?_ fun i => ?_)))
    · change (timePoint p.1).1 0 = (timePoint (0 : Fin l → ℝ)).1 0 + T p.1 0
      rw [hT0]
      simp [timePoint, sub_eq_add_neg]
    · change (timePoint p.1).1 i.succ = (timePoint (0 : Fin l → ℝ)).1 i.succ + T p.1 i.succ
      rw [hTs]
      simp [timePoint]
  let G (p : (Fin l → ℝ) × M) : B →L[ℝ] V :=
    mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡 n)) 𝓘(ℝ, V) (fun q : (Fin l → ℝ) × M => J q.1 q.2) p
  have hde (p : (Fin l → ℝ) × M) :
      HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod (𝓡 n)) 𝓘(ℝ, HigherBord.Ambient r n l) e p
        (Λ.comp ((G p).prod (ContinuousLinearMap.fst ℝ _ _))) := by
    have h₁ : HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod (𝓡 n)) 𝓘(ℝ, V × (Fin l → ℝ))
        (fun q : (Fin l → ℝ) × M => (J q.1 q.2, q.1)) p
        ((G p).prod (ContinuousLinearMap.fst ℝ _ _)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (hJ.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt.prodMk (hasMFDerivAt_fst p)
    have h₂ : HasFDerivAt (fun v => (0, 0, (timePoint (0 : Fin l → ℝ)).1) + Λ v) Λ
        (J p.1 p.2, p.1) := Λ.hasFDerivAt.const_add _
    rw [show e = (fun v => (0, 0, (timePoint (0 : Fin l → ℝ)).1) + Λ v) ∘
      fun q : (Fin l → ℝ) × M => (J q.1 q.2, q.1) from funext heΛ]
    exact h₂.hasMFDerivAt.comp p h₁
  let D (t x) : EuclideanSpace ℝ (Fin n) →L[ℝ] V := mfderiv (𝓡 n) 𝓘(ℝ, V) (J t) x
  have hG (t x) (b : EuclideanSpace ℝ (Fin n)) : G (t, x) (0, b) = D t x b :=
    (mfderiv_prod_eq_add_apply (hJ.mdifferentiableAt (by simp))).trans
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))
  have hGs (t x) (a : Fin l → ℝ) (b : EuclideanSpace ℝ (Fin n)) :
      G (t, x) (a, b) = G (t, x) (a, 0) + D t x b := by
    rw [← hG, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hT {a : Fin l → ℝ} (ha : T a = 0) : a = 0 := funext fun i => by rw [← hTs a, ha]; rfl
  have hinj (p : (Fin l → ℝ) × M) {u : B} (hu : Λ (G p u, u.1) = 0) : u = 0 := by
    have h₁ : u.1 = 0 := hT (congrArg (fun z : HigherBord.Ambient r n l => z.2.2) hu)
    have h₂ : G p u = 0 := Prod.ext (congrArg (fun z : HigherBord.Ambient r n l => z.1) hu)
      (congrArg (fun z : HigherBord.Ambient r n l => z.2.1) hu)
    obtain ⟨a, b⟩ := u
    obtain rfl : a = 0 := h₁
    exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 (hd p.1 p.2) b ((hG _ _ b).symm.trans h₂))
  have he : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 n)) 𝓘(ℝ, HigherBord.Ambient r n l) ∞ e :=
    ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff.comp hJ).prodMk_space
      (((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff.comp hJ).prodMk_space
        (contDiff_timePoint.contMDiff.comp contMDiff_fst))
  have hemb' : IsEmbedding e :=
    (⟨Total.isInducing_toAmbient, Total.toAmbient_injective⟩ : IsEmbedding _).comp hemb
  have heq (p : (Fin l → ℝ) × M) : ∃ (c : ℕ) (F : HigherBord.Ambient r n l → Fin c → ℝ),
      c + (n + l) = Module.finrank ℝ (HigherBord.Ambient r n l) ∧
        IsLocalEquation (Total.toAmbient '' range (familyPoint J)) (e p) F ∧
        ∀ v, fderiv ℝ F (e p) v = 0 ↔ ∃ u : B, Λ (G p u, u.1) = v := by
    let _ : ChartedSpace B ((Fin l → ℝ) × M) :=
      inferInstanceAs (ChartedSpace (ModelProd (Fin l → ℝ) (EuclideanSpace ℝ (Fin n))) _)
    have : IsManifold 𝓘(ℝ, B) ∞ ((Fin l → ℝ) × M) := by
      rw [modelWithCornersSelf_prod]
      exact inferInstanceAs (IsManifold (𝓘(ℝ, Fin l → ℝ).prod (𝓡 n)) ∞ ((Fin l → ℝ) × M))
    have h₁ : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, HigherBord.Ambient r n l) ∞ e := by
      rw [modelWithCornersSelf_prod]
      exact he
    have h₂ : HasMFDerivAt 𝓘(ℝ, B) 𝓘(ℝ, HigherBord.Ambient r n l) e p
        (Λ.comp ((G p).prod (ContinuousLinearMap.fst ℝ _ _))) := by
      rw [modelWithCornersSelf_prod]
      exact hde p
    obtain ⟨c, F, hc, hF, hker⟩ := CobordismSingularities.exists_isLocalEquation_of_param
      (N := Total.toAmbient '' range (familyPoint J)) h₁ (x := p) (by
        rw [h₂.mfderiv]
        exact (injective_iff_map_eq_zero _).2 fun u hu => hinj p hu)
      (Eventually.of_forall fun y => ⟨_, ⟨y, rfl⟩, rfl⟩) fun W hW => by
        rw [hemb'.isInducing.nhds_eq_comap] at hW
        obtain ⟨U, hU, hUW⟩ := hW
        filter_upwards [hU]
        rintro _ hz ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, hUW hz, rfl⟩
    refine ⟨c, F, ?_, hF, fun v => ?_⟩
    · simpa [B, Module.finrank_prod, add_comm] using hc
    · rw [hker v, h₂.mfderiv]
      rfl
  have hsum (a : Fin l → ℝ) : T a ∈ simplexDirection l :=
    (mem_simplexDirection _).2 (by simp [Fin.sum_univ_succ, hT0, hTs])
  have hdir {w : Fin (l + 1) → ℝ} (hw : w ∈ simplexDirection l) : T (fun i => w i.succ) = w := by
    have h := (mem_simplexDirection w).1 hw
    rw [Fin.sum_univ_succ] at h
    refine funext (Fin.cases ?_ fun i => hTs _ i)
    rw [hT0]
    linarith
  have hbddS : Bornology.IsBounded (Prod.fst '' range (familyPoint J)) := hbdd.subset (by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩)
  let τ : PBordSimplex r n n K l :=
    { I := I
      M := range (familyPoint J)
      subset_box := by
        rintro _ ⟨q, rfl⟩
        exact hbox q
      isBounded := hbddS
      isClosed := hcl
      proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbddS hcl hK hKc
      submersion := by
        rintro _ ⟨p, rfl⟩
        obtain ⟨c, F, hc, hF, hker⟩ := heq p
        refine ⟨⟨_, ⟨p, rfl⟩, rfl⟩, c, F, hc, hF, fun v hv => ?_, fun w hw =>
          ⟨_, (hker _).2 ⟨(fun i => w i.succ, 0), rfl⟩, hdir hw⟩⟩
        obtain ⟨u, rfl⟩ := (hker v).1 hv
        exact hsum u.1
      cut_submersive := by
        rintro i j _ ⟨⟨t, x⟩, rfl⟩ h1 h2
        obtain ⟨c, F, hc, hF, hker⟩ := heq (t, x)
        refine ⟨⟨_, ⟨(t, x), rfl⟩, rfl⟩, c, F, hc, hF, fun v hv => ?_, fun w hw => ?_⟩
        · obtain ⟨u, rfl⟩ := (hker v).1 hv
          exact ⟨trivial, hsum u.1⟩
        · let a : Fin l → ℝ := fun i => w.2 i.succ
          obtain ⟨b, hb⟩ := hcut t x i j h1 h2 fun i' =>
            if h : i ≤ i' then w.1 ⟨i', h⟩ - (G (t, x) (a, 0)).2 i' else 0
          refine ⟨_, (hker _).2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i' => ?_) (hdir hw.2)⟩
          refine (congrArg (fun v : V => v.2 i') (hGs t x a b)).trans ?_
          exact (congrArg (_ + ·) ((hb i' i'.2).trans (dif_pos i'.2))).trans (add_sub_cancel _ _) }
  refine ⟨τ, rfl, rfl, fun p => ?_⟩
  obtain ⟨c, F, -, hF, hker⟩ := heq p
  ext u
  rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF ⟨_, ⟨p, rfl⟩, rfl⟩]
  refine (hker _).trans ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, h⟩
    obtain rfl : a = 0 := hT (congrArg (fun z : HigherBord.Ambient r n l => z.2.2) h)
    refine ⟨b, (hG p.1 p.2 b).symm.trans ?_⟩
    exact congrArg (fun z : HigherBord.Ambient r n l => ((z.1, z.2.1) : V)) h
  · rintro ⟨b, rfl⟩
    refine ⟨(0, b), ?_⟩
    rw [hG p.1 p.2 b]
    exact Prod.ext rfl (Prod.ext rfl (map_zero T))

end FurtherNotions
