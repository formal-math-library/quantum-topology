/-
Families of embeddings of a compact manifold as simplices of embedded bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClosedFamilySimplex
import Canon.Lemmas.Bordism.Higher.EmbeddedImage

/-!
# Embedded bordisms given by families of embeddings

A smooth family over `ℝ^l` of immersions of a manifold of dimension `n` in `ℝ^r × ℝ^n`, closedly
embedded in the ambient space and bounded in `ℝ^r`, with the boundary outside the open boxes and
submersive to the free coordinates at every cut, is an `l`-simplex of the embedded bordisms: its
points are those in the boxes, and its vertical tangent spaces are the images of the tangent
spaces of the manifold. For embeddings of a compact manifold the family is closedly embedded. No
framing is needed.

## Main results

* `FusionFieldTheory.exists_pBordSimplex_of_isClosedEmbedding`: the simplex.
* `FusionFieldTheory.exists_pBordSimplex_familyPoint`: for a compact manifold.
-/

open Bundle Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {r n l : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {IM : ModelWithCorners ℝ B H} [IsManifold IM ∞ M]

/-- A bounded smooth family of immersions, closedly embedded in the ambient space, with the
boundary outside the boxes and submersive at the cuts, is a simplex of the space of embedded
bordisms on the points in the boxes, with the images of the tangent spaces as vertical tangent
spaces. -/
theorem exists_pBordSimplex_of_isClosedEmbedding (hB : Module.finrank ℝ B = n) {K : Fin n → ℕ}
    (I : ∀ i, IntSimplex (K i) l)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hemb : IsClosedEmbedding fun q : (Fin l → ℝ) × M => (familyPoint J q).toAmbient)
    (hd : ∀ t x, Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × M => (J q.1 q.2).1))
    (hbdry : ∀ q : (Fin l → ℝ) × M, IM.IsBoundaryPoint q.2 →
      (familyPoint J q).2 ∉ boxFamily I)
    (hcut : ∀ t x, (familyPoint J (t, x)).2 ∈ boxFamily I → ∀ i j,
      (I i).a j (timePoint t) ≤ (J t x).2 i → (J t x).2 i ≤ (I i).b j (timePoint t) →
      ∀ w : Fin n → ℝ, ∃ v : TangentSpace IM x, ∀ i', i ≤ i' →
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x v).2 i' = w i') :
    ∃ τ : PBordSimplex r n n K l, τ.I = I ∧
      τ.M = familyPoint J '' {q | (familyPoint J q).2 ∈ boxFamily I} ∧
      IsEmbedding (familyPoint J) ∧
      ∀ q, (familyPoint J q).2 ∈ boxFamily I →
        verticalSpace τ.M (familyPoint J q) = LinearMap.range
          (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1) q.2).toLinearMap := by
  let V := (Fin r → ℝ) × (Fin n → ℝ)
  have hJt : ∀ t, ContMDiff IM 𝓘(ℝ, V) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  -- the map to the ambient space
  let e : (Fin l → ℝ) × M → Ambient r n l := fun p => (familyPoint J p).toAmbient
  have he : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) ∞ e :=
    ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff.comp hJ).prodMk_space
      (((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff.comp hJ).prodMk_space
        (contDiff_timePoint.contMDiff.comp contMDiff_fst))
  have hpt : Continuous (familyPoint J) :=
    (continuous_fst.comp hJ.continuous).prodMk ((continuous_snd.comp hJ.continuous).prodMk
      ((contDiff_timePoint.continuous.comp continuous_fst).subtype_mk _))
  let tp : Ambient r n l →L[ℝ] (Fin l → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have htp : tp ∘ e = Prod.fst := funext fun p => funext fun i => by
    simp [tp, e, familyPoint, timePoint, Total.toAmbient]
  let ι : V →L[ℝ] Ambient r n l := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).prod 0)
  -- the differential
  have hde0 : ∀ t x (v : TangentSpace IM x),
      mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e (t, x) ((0 : Fin l → ℝ), v) =
        ι (mfderiv IM 𝓘(ℝ, V) (J t) x v) := by
    intro t x v
    refine (mfderiv_prod_eq_add_apply (he.mdifferentiableAt (by simp))).trans ?_
    refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
    let g : V → Ambient r n l := fun u => ((0, 0, (timePoint t).1) : Ambient r n l) + ι u
    have hg : ∀ u, HasFDerivAt g ι u := fun u => ι.hasFDerivAt.const_add _
    have h : (fun z => e (t, z)) = g ∘ J t := funext fun z =>
      Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (add_zero _).symm)
    have hc : mfderiv IM 𝓘(ℝ, Ambient r n l) (g ∘ J t) x =
        ι.comp (mfderiv IM 𝓘(ℝ, V) (J t) x) := by
      rw [mfderiv_comp x (hg _).differentiableAt.mdifferentiableAt
        ((hJt t).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hg _).fderiv]
      rfl
    change mfderiv IM 𝓘(ℝ, Ambient r n l) (fun z => e (t, z)) x v = _
    rw [h]
    exact DFunLike.congr_fun hc v
  have htd : ∀ p w, tp (mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e p w) =
      w.1 := by
    intro p w
    have hc := mfderiv_comp p ((tp.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp) (x := p))
    rw [htp, mfderiv_fst, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
    exact (congrArg (fun L => L w) hc).symm
  have hvec : ∀ t x w, tp (mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e (t, x) w)
      = 0 → mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e (t, x) w =
        ι (mfderiv IM 𝓘(ℝ, V) (J t) x w.2) := by
    intro t x w h
    rw [htd] at h
    obtain ⟨w₁, w₂⟩ := w
    subst h
    exact hde0 t x w₂
  have hde : ∀ p, Injective
      (mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e p) := by
    rintro ⟨t, x⟩
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : w.1 = 0 := (htd _ w).symm.trans (by rw [hw]; exact map_zero tp)
    have h2 := (hvec t x w (by rw [hw]; exact map_zero tp)).symm.trans hw
    have h3 : mfderiv IM 𝓘(ℝ, V) (J t) x w.2 = 0 :=
      Prod.ext (congrArg (fun z : Ambient r n l => z.1) h2)
        (congrArg (fun z : Ambient r n l => z.2.1) h2)
    exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (hd t x) w.2 h3)
  have hfin : Module.finrank ℝ ((Fin l → ℝ) × B) = n + l := by
    simp [Module.finrank_prod, hB, add_comm]
  let S : Set (Total r n l) := familyPoint J '' {q | (familyPoint J q).2 ∈ boxFamily I}
  obtain ⟨O, hOo, hO⟩ := exists_isOpen_ambient_box r I
  have himg : Total.toAmbient '' S = range e ∩ O := by
    ext z
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨mem_range_self q, (hO _).2 hq⟩
    · rintro ⟨⟨q, rfl⟩, hz⟩
      exact ⟨_, ⟨q, (hO _).1 hz, rfl⟩, rfl⟩
  -- the equations and the tangent spaces
  let D : (Fin l → ℝ) × M → ((Fin l → ℝ) × B) →ₗ[ℝ] Ambient r n l :=
    fun p => (mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e p).toLinearMap
  have heq : ∀ p, (familyPoint J p).2 ∈ boxFamily I → ∃ (c : ℕ) (G : Ambient r n l → Fin c → ℝ),
      c + (n + l) = Module.finrank ℝ (Ambient r n l) ∧
        IsLocalEquation (Total.toAmbient '' S) (e p) G ∧
        (∀ v, fderiv ℝ G (e p) v = 0 → v.2.2 ∈ simplexDirection l) ∧
        LinearMap.ker (fderiv ℝ G (e p) : Ambient r n l →ₗ[ℝ] Fin c → ℝ) =
          LinearMap.range (D p) := by
    intro p hp
    have hint : (𝓘(ℝ, Fin l → ℝ).prod IM).IsInteriorPoint p := by
      have h : p ∈ (𝓘(ℝ, Fin l → ℝ)).interior (Fin l → ℝ) ×ˢ IM.interior M :=
        ⟨BoundarylessManifold.isInteriorPoint,
          (IM.isInteriorPoint_iff_not_isBoundaryPoint p.2).2 fun hb => hbdry p hb hp⟩
      rwa [← ModelWithCorners.interior_prod] at h
    obtain ⟨c, G, hc, hG⟩ := exists_isLocalEquation_range_of_isInteriorPoint he hemb hde hint
    rw [hfin] at hc
    refine ⟨c, G, hc, himg ▸ (isLocalEquation_inter_iff hOo ((hO _).2 hp) G).2 hG,
      fun v hv => hG.mem_simplexDirection (fun y hy => ?_) (mem_range_self p) hv, ?_⟩
    · obtain ⟨q, rfl⟩ := hy
      simpa [e, familyPoint, Total.toAmbient] using (timePoint q.1).2
    obtain ⟨hGs, hGsur, U, hUo, hpU, hUeq⟩ := id hG
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨w, rfl⟩
      have hev : (G ∘ e) =ᶠ[𝓝 p] fun _ => (0 : Fin c → ℝ) := by
        filter_upwards [(hUo.preimage he.continuous).mem_nhds hpU] with q hq
        exact (hUeq.subset ⟨mem_range_self q, hq⟩).1
      have hc := mfderiv_comp p (hGs.contMDiff.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp) (x := p))
      rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv] at hc
      exact (congrArg (fun L => L w) hc).symm
    · rw [LinearMap.finrank_range_of_inj (f := D p) (hde p)]
      have h1 := LinearMap.finrank_range_add_finrank_ker
        (fderiv ℝ G (e p) : Ambient r n l →ₗ[ℝ] Fin c → ℝ)
      rw [LinearMap.range_eq_top.2 hGsur, finrank_top, Module.finrank_fin_fun] at h1
      change Module.finrank ℝ ((Fin l → ℝ) × B) = _
      omega
  have hclosed : IsClosed (range (familyPoint J)) := by
    have hinjA : Injective (Total.toAmbient (r := r) (d := n) (l := l)) := fun a b h =>
      Prod.ext (congrArg (fun z : Ambient r n l => z.1) h)
        (Prod.ext (congrArg (fun z : Ambient r n l => z.2.1) h)
          (Subtype.ext (congrArg (fun z : Ambient r n l => z.2.2) h)))
    rw [← preimage_image_eq (range (familyPoint J)) hinjA, ← range_comp]
    exact hemb.isClosed_range.preimage Total.continuous_toAmbient
  have hcl : ∀ y ∈ closure S, y.2 ∈ boxFamily I → y ∈ S := by
    intro y hy hb
    obtain ⟨q, rfl⟩ := hclosed.closure_subset (closure_mono (image_subset_range _ _) hy)
    exact ⟨q, hb, rfl⟩
  have hbddS : Bornology.IsBounded (Prod.fst '' S) := hbdd.subset (by
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩)
  -- the directions of the simplex
  have htot : ∀ p w (a : Fin (l + 1) → ℝ), a ∈ simplexDirection l →
      (D p w).2.2 ∈ simplexDirection l → w.1 = (fun i : Fin l => a i.succ) →
      (D p w).2.2 = a := by
    intro p w a ha hv hw
    have h2 : ∀ i : Fin l, (D p w).2.2 i.succ = a i.succ := fun i =>
      (congrFun (htd p w) i).trans (congrFun hw i)
    refine funext (Fin.cases ?_ h2)
    have ha' : ∑ i, a i = 0 := (mem_simplexDirection a).1 ha
    have hv' : ∑ i, (D p w).2.2 i = 0 := (mem_simplexDirection _).1 hv
    rw [Fin.sum_univ_succ] at ha' hv'
    simp only [h2] at hv'
    exact show (D p w).2.2 0 = a 0 by linarith
  let τ : PBordSimplex r n n K l :=
    { I := I
      M := S
      subset_box := by
        rintro _ ⟨q, hq, rfl⟩
        exact hq
      isBounded := hbddS
      isClosed := hcl
      proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbddS hcl hK hKc
      submersion := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨c, G, hc, hG, hdir, hker⟩ := heq p hp
        refine ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, c, G, hc, hG, fun v hv => hdir v hv, fun w hw => ?_⟩
        have hmem := hker.ge (LinearMap.mem_range_self (D p)
          ((fun i : Fin l => w i.succ), (0 : B)))
        exact ⟨_, hmem, htot p _ w hw (hdir _ hmem) rfl⟩
      cut_submersive := by
        rintro i j _ ⟨⟨t, x⟩, hp, rfl⟩ h1 h2
        obtain ⟨c, G, hc, hG, hdir, hker⟩ := heq (t, x) hp
        refine ⟨⟨_, ⟨(t, x), hp, rfl⟩, rfl⟩, c, G, hc, hG,
          fun v hv => ⟨trivial, hdir v hv⟩, fun w hw => ?_⟩
        let a : (Fin l → ℝ) × B := ((fun i => w.2 i.succ), 0)
        obtain ⟨v, hv⟩ := hcut t x hp i j h1 h2 fun i' =>
          if h : i ≤ i' then w.1 ⟨i', h⟩ - (D (t, x) a).2.1 i' else 0
        let b : (Fin l → ℝ) × B := (0, v)
        have hmem := hker.ge (LinearMap.mem_range_self (D (t, x)) (a + b))
        refine ⟨_, hmem, Prod.ext (funext fun k => ?_)
          (htot (t, x) _ w.2 hw.2 (hdir _ hmem) (add_zero a.1))⟩
        have hb : (D (t, x) b).2.1 k.1 = w.1 k - (D (t, x) a).2.1 k.1 := by
          have h : D (t, x) b = ι (mfderiv IM 𝓘(ℝ, V) (J t) x v) := hde0 t x v
          rw [h]
          exact (hv k.1 k.2).trans (dif_pos k.2)
        change (D (t, x) (a + b)).2.1 k.1 = w.1 k
        rw [map_add]
        change (D (t, x) a).2.1 k.1 + (D (t, x) b).2.1 k.1 = w.1 k
        rw [hb]
        ring }
  refine ⟨τ, rfl, rfl, IsEmbedding.of_comp hpt Total.continuous_toAmbient hemb.isEmbedding,
    fun p hp => ?_⟩
  obtain ⟨c, G, -, hG, -, hker⟩ := heq p hp
  have hT : tangentSpace (Total.toAmbient '' S) (familyPoint J p).toAmbient =
      LinearMap.range (D p) :=
    (tangentSpace_eq_ker hG ⟨_, ⟨p, hp, rfl⟩, rfl⟩).trans hker
  ext u
  rw [verticalSpace, Submodule.mem_comap, hT]
  change ((u.1, u.2, 0) : Ambient r n l) ∈ _ ↔ _
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨t, x⟩ := p
    change mfderiv (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, Ambient r n l) e (t, x) w = _ at hw
    have h0 := hvec t x w (by rw [hw]; simp [tp]; rfl)
    rw [hw] at h0
    exact ⟨w.2, (congrArg (fun z : Ambient r n l => ((z.1, z.2.1) : V)) h0).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨((0 : Fin l → ℝ), v), hde0 p.1 p.2 v⟩

/-- A bounded smooth family of embeddings of a compact manifold, with the boundary outside the
boxes and submersive at the cuts, is a simplex of the space of embedded bordisms on the points in
the boxes, with the images of the tangent spaces as vertical tangent spaces. -/
theorem exists_pBordSimplex_familyPoint {H : Type} [TopologicalSpace H] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [IsManifold IM ∞ M] [CompactSpace M] {K : Fin n → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hinj : ∀ t, Injective (J t))
    (hd : ∀ t x, Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × M => (J q.1 q.2).1))
    (hbdry : ∀ q : (Fin l → ℝ) × M, IM.IsBoundaryPoint q.2 →
      (familyPoint J q).2 ∉ boxFamily I)
    (hcut : ∀ t x, (familyPoint J (t, x)).2 ∈ boxFamily I → ∀ i j,
      (I i).a j (timePoint t) ≤ (J t x).2 i → (J t x).2 i ≤ (I i).b j (timePoint t) →
      ∀ w : Fin n → ℝ, ∃ v : TangentSpace IM x, ∀ i', i ≤ i' →
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x v).2 i' = w i') :
    ∃ τ : PBordSimplex r n n K l, τ.I = I ∧
      τ.M = familyPoint J '' {q | (familyPoint J q).2 ∈ boxFamily I} ∧
      IsEmbedding (familyPoint J) ∧
      ∀ q, (familyPoint J q).2 ∈ boxFamily I →
        verticalSpace τ.M (familyPoint J q) = LinearMap.range
          (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1) q.2).toLinearMap := by
  let e : (Fin l → ℝ) × M → Ambient r n l := fun p => (familyPoint J p).toAmbient
  have he : Continuous e := (continuous_fst.comp hJ.continuous).prodMk
    ((continuous_snd.comp hJ.continuous).prodMk
      (contDiff_timePoint.continuous.comp continuous_fst))
  have einj : Injective e := fun p q h => by
    have h1 : p.1 = q.1 := funext fun i => by
      simpa [e, familyPoint, timePoint, Total.toAmbient] using
        congrFun (congrArg (fun z : Ambient r n l => z.2.2) h) i.succ
    refine Prod.ext h1 (hinj p.1 ?_)
    have h2 : ((J p.1 p.2).1, (J p.1 p.2).2) = ((J q.1 q.2).1, (J q.1 q.2).2) :=
      Prod.ext (congrArg (fun z : Ambient r n l => z.1) h)
        (congrArg (fun z : Ambient r n l => z.2.1) h)
    rw [h1] at h2 ⊢
    exact h2
  let tp : Ambient r n l →L[ℝ] (Fin l → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have htp : tp ∘ e = Prod.fst := funext fun p => funext fun i => by
    simp [tp, e, familyPoint, timePoint, Total.toAmbient]
  have hemb : IsClosedEmbedding e := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap he einj ?_
    refine (isProperMap_of_comp_of_t2 he tp.continuous ?_).isClosedMap
    rw [htp]
    exact isProperMap_fst_of_compactSpace
  exact exists_pBordSimplex_of_isClosedEmbedding finrank_euclideanSpace_fin I J hJ hemb hd hbdd
    hbdry hcut

end FusionFieldTheory
