import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.Limits.FibreLimitExistence
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.Limits.LimitEdgeTransport
import Canon.Lemmas.InfinityCat.Monadicity.SplitLimits
import Canon.Lemmas.InfinityCat.StableSections.Values
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Restriction of coCartesian sections preserves split totalisations

Let `q` be a coCartesian fibration over a quasicategory and `z : L ⟶ K` a map such that every
vertex of `K` receives an edge from the image of `z`.  The values at `k` of a cosimplicial object
of coCartesian sections are the transports of those at a vertex in the image, so they are split
when the restriction along `z` is split.  Split objects have absolute limits, which give a limit
of sections vertex by vertex, again coCartesian, and restriction preserves it.  With
conservativity this makes restriction along such a `z` comonadic, as pullback of quasi-coherent
sheaves along an atlas is.

See more: Lurie, *Higher algebra*, Lemma 4.7.3.12 and Corollary 4.7.5.3.

## Main results

* `InfinityCat.isSplit_fullSectionsValue_of_edge`: splitness spreads along edges.
* `InfinityCat.exists_isFinalCone_fullSections_of_isSplit`: the limit.
* `InfinityCat.hasPreservedTotalization_coCartesianSectionsRestrict`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K L : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : K ⟶ S}
  {P : Set (((ihom K).obj X) _⦋0⦌)}

/-- The value of a section, as a map to the total space. -/
theorem fullSectionsValue_comp_fibre_ι (k : K _⦋0⦌) :
    fullSectionsValue q u P k ≫ (fibre q (u.app _ k)).ι =
      lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (fullSections q u P).ι := by
  rw [Category.assoc]
  refine (congrArg (Subcomplex.homOfLE _ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
  ext m a
  rfl

/-- The values of sections with coCartesian edges at the end of an edge are the transports of
those at its start, so they are split when these are. -/
theorem isSplit_fullSectionsValue_of_edge (hq : IsCoCartesianFibration q)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    {d : CosimplicialObjectIn (fullSections q u P : SSet.{u})} {l k : K _⦋0⦌} (f : Edge l k)
    (hd : IsSplitCosimplicialObject (d ≫ fullSectionsValue q u P l)) :
    IsSplitCosimplicialObject (d ≫ fullSectionsValue q u P k) := by
  have := hq.1
  have : Quasicategory (fibre q (u.app _ k) : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (f.map u)
  obtain ⟨θ, ⟨hθq, hθe⟩, hθ₀, hθ₁⟩ := id hF
  let C : SSet.{u} := fullSections q u P
  let U : K ⊗ C ⟶ X := MonoidalClosed.uncurry (fullSections q u P).ι
  let G : C ⊗ Δ[1] ⟶ X := lift (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) (fst _ _) ≫ U
  have hend : ∀ j : K _⦋0⦌, lift (SSet.const j) (𝟙 C) ≫ U =
      fullSectionsValue q u P j ≫ (fibre q (u.app _ j)).ι := fun j =>
    (fullSectionsValue_comp_fibre_ι j).symm
  have hU : U ≫ q = fst _ _ ≫ u :=
    uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left : fullSections q u P ≤ sections q u))
  have hG₀ : ι₀ ≫ G = fullSectionsValue q u P l ≫ (fibre q (u.app _ l)).ι := by
    rw [← hend, comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero,
      f.src_eq]
  have hG₁ : ι₁ ≫ G = fullSectionsValue q u P k ≫ (fibre q (u.app _ k)).ι := by
    rw [← hend, comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one,
      f.tgt_eq]
  refine (hd.map F).of_areNaturallyEquivalent ?_
  rw [Category.assoc]
  refine AreNaturallyEquivalent.comp_left ?_ d
  refine Straightening.areNaturallyEquivalent_of_transformations hq (f.map u).tgt_eq
    (G := fullSectionsValue q u P l ▷ Δ[1] ≫ θ) (G' := G) ⟨?_, fun v => ?_⟩ ⟨?_, fun v => ?_⟩
    ?_ ?_ hG₁
  · rw [Category.assoc, hθq, whiskerRight_snd_assoc]
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hθe _
  · rw [Category.assoc, hU, lift_fst_assoc, Category.assoc, yonedaEquiv_symm_comp]
    rfl
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr
      ((hP v.1 v.2.1).1 ((vertex_mem_fullSubcomplex_iff _).1 v.2.2) f.edge)
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (congrArg (fun φ : K ⟶ X => φ.app _ f.edge)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (fullSections q u P).ι v)).symm
    exact congrArg (U.app _) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply f.edge) rfl)
  · rw [ι₀_comp_assoc, hθ₀, hG₀]
  · rw [ι₁_comp_assoc, hθ₁]
    exact (Category.assoc _ _ _).symm

open relativeLimitCones

/-- **A cosimplicial object of coCartesian sections that is split at every vertex has a limit**,
computed vertex by vertex and absolute there. -/
theorem exists_isFinalCone_fullSections_of_isSplit (hq : IsCoCartesianFibration q)
    {E : Set (K _⦋1⦌)}
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    (d : CosimplicialObjectIn (fullSections q u P : SSet.{u}))
    (hd : ∀ k, IsSplitCosimplicialObject (d ≫ fullSectionsValue q u P k)) :
    ∃ (h : nerve (DeltaN.{u} 1) ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}))
      (x : (fullSections q u P : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧
        IsFinalCone h x ∧
          ∀ (k : K _⦋0⦌) (Y : SSet.{u}) [Quasicategory Y]
            (G : (fibre q (u.app _ k) : SSet.{u}) ⟶ Y),
            IsFinalCone (h ≫ fullSectionsValue q u P k ≫ G)
              ((fullSectionsValue q u P k ≫ G).app _ x) := by
  have := hq.1
  let N : SSet.{u} := nerve (DeltaN.{u} 1)
  let inc : (fullSections q u P : SSet.{u}) ⟶ (sections q u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  let Q : (relativeLimitCones q N) _⦋0⦌ → Prop := fun z =>
    ∀ (s : S _⦋0⦌) (h : N ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})) (x : (fibre q s : SSet.{u}) _⦋0⦌),
      h ≫ (fibre q s).ι = coneAt z → x.1 = apexAt z →
        IsFinalCone h x ∧ ∀ (Y : SSet.{u}) [Quasicategory Y] (G : (fibre q s : SSet.{u}) ⟶ Y),
          IsFinalCone (h ≫ G) (G.app _ x)
  obtain ⟨h, x, hd₁, hx, hh, hk⟩ := exists_isFinalCone_sections_of_diagram (d ≫ inc) (Q := Q)
    fun dg hdg k => by
      obtain ⟨z, hz, hzQ⟩ := exists_cone_over (fun s h x => IsFinalCone h x ∧
          ∀ (Y : SSet.{u}) [Quasicategory Y] (G : (fibre q s : SSet.{u}) ⟶ Y),
            IsFinalCone (h ≫ G) (G.app _ x)) (dg.app _ k) fun s d' hd' => by
        have hv : d' ≫ (fibre q s).ι =
            (d ≫ fullSectionsValue q u P k) ≫ (fibre q (u.app _ k)).ι := by
          refine hd'.trans (Eq.trans ?_ ((Category.assoc d _ _).trans
            (congrArg (d ≫ ·) (fullSectionsValue_comp_fibre_ι k))).symm)
          rw [show SSet.yonedaEquiv.symm (dg.app _ k) = (SSet.const k : Δ[0] ⟶ _) ≫ dg from
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, const_comp, SSet.yonedaEquiv_const]),
            relativeDiagrams.diagram_natural, hdg]
          ext m a
          rfl
        let n₀ : N _⦋0⦌ := nerveEquiv.symm (DeltaN.of fun _ => ⦋0⦌)
        obtain rfl : s = u.app _ k := by
          rw [← (vertex_mem_fibre_iff q s (d'.app _ n₀).1).1 (d'.app _ n₀).2,
            show (d'.app _ n₀).1 = _ from congrArg (fun φ : N ⟶ X => φ.app _ n₀) hv]
          exact (vertex_mem_fibre_iff q _ _).1
            ((d ≫ fullSectionsValue q u P k).app _ n₀).2
        obtain rfl := (cancel_mono (fibre q (u.app _ k)).ι).1 hv
        have : Quasicategory (fibre q (u.app _ k) : SSet.{u}) := quasicategory_fibre q _
        obtain ⟨h', x', h₁, h₀, hh', hG⟩ := (hd k).exists_isFinalCone
        exact ⟨h', x', h₁, h₀, hh', hG⟩
      exact ⟨z, hz, isFinalOver_toDiagrams hq z fun s h x a b => (hzQ s h x a b).1, hzQ⟩
  -- the cones as one family over `K`
  let H := MonoidalClosed.uncurry (h ≫ (sections q u).ι)
  have hx' : MonoidalClosed.uncurry (const (X := N) x ≫ (sections q u).ι) =
      fst K N ≫ (homVertexEquiv K X).symm x.1 := by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, const_comp]
    conv_lhs => rw [show (sections q u).ι.app _ x = x.1 from rfl,
      ← (homVertexEquiv K X).apply_symm_apply x.1]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hbase : ((homVertexEquiv K X).symm x.1) ≫ q = u := by
    have hxm := (vertex_mem_fibre_iff _ _ _).1 x.2
    exact (homVertexEquiv K S).injective ((congrArg (((ihom K).map q).app _)
      ((homVertexEquiv K X).apply_symm_apply x.1)).trans hxm)
  obtain ⟨c, hcone, hapex⟩ := relativeLimitCones.exists_hom (p := q) (L := N) (T := K)
    (lift (fst _ _ ≫ snd N K) (lift (fst _ _ ≫ fst N K) (snd _ _)) ≫ H)
    ((homVertexEquiv K X).symm x.1) (by
      have e : K ◁ ι₀ ≫ H = fst K N ≫ (homVertexEquiv K X).symm x.1 := by
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hx]
        exact hx'
      ext m ⟨l, k⟩
      exact congrArg (fun φ : K ⊗ N ⟶ X => φ.app m (k, l)) e)
    (by rw [Category.assoc, uncurry_sections_comp, hbase]; rfl)
  have hval : ∀ k, (h ≫ sectionValue q u k) ≫ (fibre q (u.app _ k)).ι = coneAt (c.app _ k) :=
    fun k => by
      rw [coneAt_app, hcone]
      ext m a
      rfl
  have hvalx : ∀ k, ((sectionValue q u k).app _ x).1 = apexAt (c.app _ k) := fun k => by
    refine Eq.trans ?_ (congrArg (fun φ : K ⟶ X => φ.app _ k) hapex).symm
    rw [show x.1 = (sections q u).ι.app _ x from rfl, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact congrArg ((MonoidalClosed.uncurry (sections q u).ι).app (op ⦋0⦌))
      (Prod.ext (const_app_vertex k x) (const_app_vertex x k).symm)
  have hcv : ∀ k, Q (c.app _ k) := fun k => by
    obtain ⟨z, hz, hza, -, hzl⟩ := hk k
    rwa [show c.app _ k = z from relativeLimitCones.vertex_ext
      (by
        rw [hz, coneAt_app, hcone]
        ext m a
        rfl)
      ((congrArg (fun φ : K ⟶ X => φ.app _ k) hapex).trans hza.symm)]
  have hxP : x.1 ∈ P := by
    refine (hP x.1 x.2).2 fun e he => ?_
    let c' : Δ[1] ⟶ relativeLimitCones q N := SSet.yonedaEquiv.symm e ≫ c
    let k₀ : K _⦋0⦌ := K.δ 1 e
    have hk₀ : c'.app _ (stdSimplex.obj₀Equiv.symm 0) = c.app _ k₀ :=
      congrArg (c.app _) (yonedaEquiv_symm_app_zero e)
    have hk₁ : c'.app _ (stdSimplex.obj₀Equiv.symm 1) = c.app _ (K.δ 0 e) :=
      congrArg (c.app _) (yonedaEquiv_symm_app_one e)
    let f : Edge (u.app _ k₀) (u.app _ (K.δ 0 e)) :=
      Edge.mk (u.app _ e) (δ_naturality_apply u 1 e).symm (δ_naturality_apply u 0 e).symm
    obtain ⟨F, hFa⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq f
    have : Quasicategory (fibre q (u.app _ (K.δ 0 e)) : SSet.{u}) := quasicategory_fibre q _
    have hedge := isCoCartesianEdge_apex_of_associatedFunctor hq f hFa c'
      (by
        rw [apex, Category.assoc, Category.assoc, show c ≫ pullback.snd _ _ ≫ q = u from
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hapex).trans hbase),
          yonedaEquiv_symm_comp]
        rfl)
      (fun s h x a b => ((hk₁ ▸ hcv (K.δ 0 e)) s h x a b).1)
      (fun l => by
        have hdl : (d.app _ l).1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
        have hl := (hP _ (d.app _ l).2.1).1 hdl e he
        rw [show (d.app _ l).1 = (d ≫ inc ≫ (sections q u).ι).app _ l from rfl,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
          ← SSet.yonedaEquiv_comp] at hl
        convert hl using 2
        rw [diagram_comp_toDiagrams]
        have e₀ : MonoidalClosed.uncurry (d ≫ inc ≫ (sections q u).ι) = K ◁ ι₁ ≫ H := by
          rw [← Category.assoc, ← hd₁, Category.assoc, MonoidalClosed.uncurry_natural_left]
        rw [e₀, cone_natural, hcone]
        ext m t
        rfl)
      (h ≫ sectionValue q u k₀) ((sectionValue q u k₀).app _ x)
      ((hval k₀).trans (congrArg coneAt hk₀).symm)
      ((hvalx k₀).trans (congrArg apexAt hk₀).symm)
      ((hcv k₀ _ _ _ (hval k₀) (hvalx k₀)).2 _ F)
    rw [apex, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hedge
    rwa [← hapex]
  have hhP : ∀ b, (h ≫ (sections q u).ι).app _ b ∈ P := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg (fun φ : N ⟶ (sections q u : SSet.{u}) => (φ.app _ l).1 ∈ P) hx).mpr ?_
      rw [const_app_vertex]
      exact hxP
    · exact (congrArg (fun φ : N ⟶ (sections q u : SSet.{u}) => (φ.app _ l).1 ∈ P) hd₁).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
  let h' : N ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}) :=
    Subcomplex.lift (h ≫ (sections q u).ι) (le_inf (by
      rintro m _ ⟨y, rfl⟩
      exact (h.app m y).2) (range_le_fullSubcomplex _ hhP))
  let x' : (fullSections q u P : SSet.{u}) _⦋0⦌ :=
    ⟨x.1, x.2, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  have hinc : h' ≫ inc = h := by
    ext m y
    rfl
  refine ⟨h', x', ?_, ?_, IsFinalCone.of_isFullInclusion (isFullInclusion_fullSections q u P)
    (show IsFinalCone (h' ≫ inc) (inc.app _ x') by rw [hinc]; exact hh), fun k Y _ G => ?_⟩
  · ext m l
    exact Subtype.ext (congrArg (fun φ : N ⟶ (sections q u : SSet.{u}) => (φ.app m l).1) hd₁)
  · rw [← cancel_mono inc, Category.assoc, hinc, hx, const_comp]
    rfl
  · change IsFinalCone (h' ≫ (inc ≫ sectionValue q u k) ≫ G) _
    rw [Category.assoc, reassoc_of% hinc, ← Category.assoc]
    exact (hcv k _ _ _ (hval k) (hvalx k)).2 Y G

end InfinityCat
