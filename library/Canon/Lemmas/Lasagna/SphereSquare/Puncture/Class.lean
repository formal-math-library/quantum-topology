/-
The vanishing of skein lasagna modules passed to a manifold into which isotopies lift.
-/
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.SphereSquare.Position.Isotopy
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Image

/-!
# Vanishing passed along a partially defined map

Let a map of an open set `V` of a manifold into a second manifold see every filling of the
second, let isotopies lift along it, and let every filling of the first manifold move into `V`.
If the skein lasagna module of the first manifold without boundary link is zero, so is that of
the second.

## Main results

* `Lasagna.IsFixingIsotopy.reverse`: an isotopy run backwards from its end.
* `Lasagna.SkeinModule.subsingleton_of_lifting`: the vanishing passes on.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Metric

noncomputable section

namespace Lasagna

universe v w u u'

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {oX : Manifold.Orientation I X}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W : Type u'} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold I' ∞ W] [T2Space W]
  {o : Manifold.Orientation I' W}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] in
/-- An isotopy run backwards from its end; it ends with the inverse of the end. -/
theorem IsFixingIsotopy.reverse {s : ℝ → X ≃ₘ^∞⟮I, I⟯ X} (h : IsFixingIsotopy s) :
    IsFixingIsotopy (fun t => (s 1).symm.trans (s (1 - t))) ∧
      ∀ x, (s 1).symm.trans (s (1 - 1)) x = (s 1).symm x := by
  refine ⟨⟨?_, fun x => ?_, fun t x hx => ?_⟩, fun x => ?_⟩
  · exact h.contMDiff.comp
      (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        ((s 1).symm.contMDiff.comp contMDiff_snd))
  · show s (1 - 0) ((s 1).symm x) = x
    rw [sub_zero, (s 1).apply_symm_apply]
  · show s (1 - t) ((s 1).symm x) = x
    have h1 : (s 1).symm x = x := (s 1).injective
      (((s 1).apply_symm_apply x).trans (h.apply_boundary 1 x hx).symm)
    rw [h1, h.apply_boundary _ x hx]
  · show s (1 - 1) ((s 1).symm x) = (s 1).symm x
    rw [sub_self, h.apply_zero]

omit [FiniteDimensional ℝ E] in
/-- A map which carries balls and surface carries support to support. -/
theorem IsCarriedTo.image_support {κ κ' : Type} [Finite κ] [Finite κ'] {L : κ → SphereLink}
    {L' : κ' → SphereLink} {bd bd' : OrientedFramedLink I X} {F : Filling oX bd L}
    {F' : Filling oX bd' L'} {ψ : X → X} {e : κ ≃ κ'}
    {g : κ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsCarriedTo ψ e g F.ball L F.surface F'.ball L' F'.surface) :
    ψ '' F.support = F'.support := by
  rw [Filling.support, Filling.support, image_union, image_iUnion, h.1,
    ← e.surjective.iUnion_comp fun j => (F'.ball j).image]
  exact congrArg _ (iUnion_congr h.2.2.2.1)

omit [FiniteDimensional ℝ E] in
/-- Renumbering keeps the support. -/
theorem Filling.support_reindex {κ κ' : Type} [Finite κ] [Finite κ'] {L : κ → SphereLink}
    {bd : OrientedFramedLink I X} (F : Filling oX bd L) (e : κ' ≃ κ) :
    (F.reindex e).support = F.support :=
  congrArg (F.surface.carrier ∪ ·) (e.surjective.iUnion_comp fun j => (F.ball j).image)

omit [FiniteDimensional ℝ E] in
/-- A filling made by an insertion lies in the support of the filling inserted into. -/
theorem IsInsertion.support_subset {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    {L₁ : ι₁ → SphereLink} {K : SphereLink} {D : Diagram L₁ K}
    {L : Option ι₂ → SphereLink} {L' : ι₁ ⊕ ι₂ → SphereLink} {bd bd' : OrientedFramedLink I X}
    {F₂ : Filling oX bd L} {F : Filling oX bd' L'}
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface) : F.support ⊆ F₂.support := by
  obtain ⟨e1, e2, hu, -, -⟩ := h
  refine union_subset ?_ (iUnion_subset ?_)
  · rw [hu]
    exact union_subset F₂.carrier_subset_support
      ((image_mono D.carrier_subset').trans (F₂.image_subset_support none))
  · rintro (j | j)
    · rintro _ ⟨p, hp, rfl⟩
      rw [e1 j p hp]
      exact F₂.image_subset_support none
        (mem_image_of_mem _ (ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp))))
    · rintro _ ⟨p, hp, rfl⟩
      rw [e2 j p hp]
      exact F₂.image_subset_support (some j) (mem_image_of_mem _ hp)

/-- **Vanishing passes along a map which isotopies lift along.**  On the open set `V` the map `g`
is smooth, injective, orientation preserving, with interior values; an isotopy which keeps a
compact set with connected complement inside `V` lifts near it; every filling can be moved into
`V`; and every filling of `W` is an image. -/
theorem SkeinModule.subsingleton_of_lifting {g : X → W} {V : Set X} (hV : IsOpen V)
    (hg : ContMDiffOn I I' ∞ g V) (hinj : InjOn g V) (hor : ∀ x ∈ V, oX.PreservesAt o g x)
    (hint : ∀ x ∈ V, I'.IsInteriorPoint (g x))
    (hconn : ∀ (n : ℕ) (L : Fin n → SphereLink)
      (G : Filling oX (OrientedFramedLink.empty I X) L), IsPreconnected G.supportᶜ)
    (hlift : ∀ (χ : ℝ → X ≃ₘ^∞⟮I, I⟯ X) (K : Set X), IsFixingIsotopy χ → IsCompact K → K ⊆ V →
      χ 1 '' K ⊆ V → IsPreconnected (χ 1 '' K)ᶜ →
      ∃ θ : ℝ → W ≃ₘ^∞⟮I', I'⟯ W, IsFixingIsotopy θ ∧ ∀ x ∈ K, ⇑(θ 1) ∘ g =ᶠ[𝓝 x] g ∘ ⇑(χ 1))
    (hmove : ∀ (n : ℕ) (L : Fin n → SphereLink)
      (G : Filling oX (OrientedFramedLink.empty I X) L),
      ∃ S : ℝ → X ≃ₘ^∞⟮I, I⟯ X, IsFixingIsotopy S ∧ S 1 '' G.support ⊆ V)
    (hsurj : ∀ (n : ℕ) (L : Fin n → SphereLink)
      (F : Filling o (OrientedFramedLink.empty I' W) L),
      ∃ G : Filling oX (OrientedFramedLink.empty I X) L, G.support ⊆ V ∧
        IsImageUnder g G.ball G.surface F.ball F.surface)
    (hX : Subsingleton (SkeinModule A oX (OrientedFramedLink.empty I X))) :
    Subsingleton (SkeinModule A o (OrientedFramedLink.empty I' W)) := by
  classical
  -- the map after the end of an isotopy
  have hgS : ∀ {S : ℝ → X ≃ₘ^∞⟮I, I⟯ X}, IsFixingIsotopy S → ∀ x, S 1 x ∈ V →
      MDifferentiableAt I I' (g ∘ S 1) x := fun {S} hS x hx =>
    (((hg.contMDiffAt (hV.mem_nhds hx))).comp x (S 1).contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)
  have himage : ∀ {κ : Type} [Finite κ] {L : κ → SphereLink}
      (G : Filling oX (OrientedFramedLink.empty I X) L) {S : ℝ → X ≃ₘ^∞⟮I, I⟯ X},
      IsFixingIsotopy S → S 1 '' G.support ⊆ V →
      ∃ P : Filling o (OrientedFramedLink.empty I' W) L,
        IsImageUnder (g ∘ S 1) G.ball G.surface P.ball P.surface ∧
        ∀ i, (P.ball i).toFun = (g ∘ S 1) ∘ (G.ball i).toFun := by
    intro κ _ L G S hS hGV
    obtain ⟨P, h1, h2, -⟩ := G.exists_image_of_subset (o' := o) (f := g ∘ S 1)
      (V := S 1 ⁻¹' V) (hV.preimage (S 1).continuous)
      (hg.comp (S 1).contMDiff.contMDiffOn fun x hx => hx)
      (hinj.comp (S 1).injective.injOn fun x hx => hx)
      (fun x hx => (hor _ hx).comp (hS.preserves oX 1 x)
        ((hg.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))
        ((S 1).mdifferentiable (by simp) x))
      (fun x hx => hint _ hx) (image_subset_iff.1 hGV)
    exact ⟨P, h1, h2⟩
  -- classes of images do not see isotopies
  have hiso : ∀ (G G' : LabelledFilling A oX (OrientedFramedLink.empty I X))
      (ψ : ℝ → X ≃ₘ^∞⟮I, I⟯ X) (e : Fin G.numBalls ≃ Fin G'.numBalls)
      (σ : Fin G.numBalls → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hG : IsCarriedTo (ψ 1) e σ G.filling.ball G.link G.filling.surface G'.filling.ball
        G'.link G'.filling.surface),
      IsFixingIsotopy ψ →
      (∀ i, DirectSum.of (fun p => A.space (G'.link (e i)) p) (G'.labelDegree (e i))
          (G'.label (e i)) =
        DirectSum.of (fun p => A.space (G'.link (e i)) p) (G.labelDegree i)
          (A.transport (σ i) (hG.2.2.2.2.2.1 i) (G.link i) (G'.link (e i))
            (hG.2.2.2.2.2.2 i) (G.labelDegree i) (G.label i))) →
      ∀ (S T : ℝ → X ≃ₘ^∞⟮I, I⟯ X), IsFixingIsotopy S → IsFixingIsotopy T →
      S 1 '' G.filling.support ⊆ V → T 1 '' G'.filling.support ⊆ V →
      ∀ (P : Filling o (OrientedFramedLink.empty I' W) G.link)
        (P' : Filling o (OrientedFramedLink.empty I' W) G'.link),
      IsImageUnder (g ∘ S 1) G.filling.ball G.filling.surface P.ball P.surface →
      IsImageUnder (g ∘ T 1) G'.filling.ball G'.filling.surface P'.ball P'.surface →
      (mk ⟨_, _, P, G.labelDegree, G.label⟩ : SkeinModule A o (OrientedFramedLink.empty I' W)) =
        (koszulSign e G.labelDegree : ℤ) • mk ⟨_, _, P', G'.labelDegree, G'.label⟩ := by
    intro G G' ψ e σ hG hψ hlab S T hS hT hSV hTV P P' hP hP'
    set χ := fun t => (((S 1).symm.trans (S (1 - t))).trans (ψ t)).trans (T t)
    have hχ : IsFixingIsotopy χ := (hS.reverse.1.trans hψ).trans hT
    have hχ1 : ∀ x, χ 1 (S 1 x) = T 1 (ψ 1 x) := fun x => by
      show T 1 (ψ 1 ((S 1).symm.trans (S (1 - 1)) (S 1 x))) = _
      rw [hS.reverse.2, (S 1).symm_apply_apply]
    have hsupp : χ 1 '' (S 1 '' G.filling.support) = T 1 '' G'.filling.support := by
      rw [← hG.image_support, image_image, image_image]
      exact image_congr fun x _ => hχ1 x
    obtain ⟨θ, hθ, hθeq⟩ := hlift χ (S 1 '' G.filling.support) hχ
      (G.filling.isCompact_support.image (S 1).continuous) hSV (hsupp ▸ hTV) (by
        rw [hsupp, ← image_compl_eq (show Bijective (⇑(T 1)) from (T 1).bijective)]
        exact (hconn _ _ G'.filling).image _ (T 1).continuous.continuousOn)
    have hmem : ∀ x ∈ G.filling.support, T 1 (ψ 1 x) ∈ V := fun x hx =>
      hTV (mem_image_of_mem _ (hG.image_support ▸ mem_image_of_mem _ hx))
    have heq : ∀ x ∈ G.filling.support, ⇑(θ 1) ∘ (g ∘ S 1) =ᶠ[𝓝 x] (g ∘ T 1) ∘ ⇑(ψ 1) :=
      fun x hx => ((hθeq _ (mem_image_of_mem _ hx)).comp_tendsto
        ((S 1).continuous.tendsto x)).trans
          (Eventually.of_forall fun y => congrArg g (hχ1 y))
    have hcar := IsCarriedTo.map (θ := ⇑(θ 1)) hG G.filling.carrier_subset_support
      G.filling.image_subset_support hP hP' (fun x _ => (ψ 1).mdifferentiable (by simp) x)
      (fun x _ => (θ 1).mdifferentiable (by simp) _)
      (fun x hx => hgS hS x (hSV (mem_image_of_mem _ hx)))
      (fun x hx => hgS hT _ (hmem x hx)) heq
    refine Eq.trans ?_ (map_zsmul (Submodule.mkQ (skeinRelations A o _)) _ _)
    exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr
      ⟨⟨_, _, P, G.labelDegree, G.label⟩, ⟨_, _, P', G'.labelDegree, G'.label⟩, θ, e, σ,
        hθ.contMDiff, hθ.apply_zero, hθ.apply_boundary, hcar, hlab, rfl⟩)))
  -- nor the choice of the move
  have hindep : ∀ {n : ℕ} {L : Fin n → SphereLink}
      (G : Filling oX (OrientedFramedLink.empty I X) L) (d : Fin n → ℤ × ℤ)
      (v : ∀ i, A.space (L i) (d i)) (S T : ℝ → X ≃ₘ^∞⟮I, I⟯ X),
      IsFixingIsotopy S → IsFixingIsotopy T → S 1 '' G.support ⊆ V → T 1 '' G.support ⊆ V →
      ∀ P P' : Filling o (OrientedFramedLink.empty I' W) L,
      IsImageUnder (g ∘ S 1) G.ball G.surface P.ball P.surface →
      IsImageUnder (g ∘ T 1) G.ball G.surface P'.ball P'.surface →
      (mk ⟨_, _, P, d, v⟩ : SkeinModule A o (OrientedFramedLink.empty I' W)) =
        mk ⟨_, _, P', d, v⟩ := by
    intro n L G d v S T hS hT hSV hTV P P' hP hP'
    refine (hiso ⟨n, L, G, d, v⟩ ⟨n, L, G, d, v⟩ (fun _ => Diffeomorph.refl I X ∞) (Equiv.refl _)
      (fun _ => Diffeomorph.refl _ _ ∞)
      ⟨?_, ?_, ?_, fun i => ?_, fun i p => rfl,
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => ?_⟩
      IsFixingIsotopy.refl (fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm) S T hS hT
      hSV hTV P P' hP hP').trans (by erw [koszulSign_refl, Units.val_one, one_smul])
    · simp
    · simp [tangentMap_id, Prod.map, Diffeomorph.coe_refl]
    · simp [tangentMap_id, Diffeomorph.coe_refl]
    · simp [Diffeomorph.coe_refl]
    · simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  -- the map on fillings
  choose S hS hSV using hmove
  choose P hP _ using fun n L (G : Filling oX (OrientedFramedLink.empty I X) L) =>
    himage G (hS n L G) (hSV n L G)
  set Ψ : (LabelledFilling A oX (OrientedFramedLink.empty I X) →₀ R) →ₗ[R]
      SkeinModule A o (OrientedFramedLink.empty I' W) :=
    Finsupp.linearCombination R fun G => mk ⟨G.numBalls, G.link, P _ _ G.filling,
      G.labelDegree, G.label⟩ with hΨ
  have hker : skeinRelations A oX (OrientedFramedLink.empty I X) ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    rintro r ((⟨n, L, G, d, v, i, a, b, x, y, rfl⟩ | ⟨G, G', ψ, e, σ, h1, h2, h3, hG, hlab, rfl⟩)
      | ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hΨ, map_sub, map_add, map_zsmul,
        Finsupp.linearCombination_single, one_smul]
    · refine ((?_ : _ = (Submodule.Quotient.mk _ : SkeinModule A o _)).trans
        ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inl
          ⟨n, L, P n L G, d, v, i, a, b, x, y, rfl⟩)))))
      rw [← Finsupp.smul_single_one _ a, ← Finsupp.smul_single_one _ b]
      rfl
    · exact sub_eq_zero.2 (hiso G G' ψ e σ hG ⟨h1, h2, h3⟩ hlab _ _ (hS _ _ _) (hS _ _ _)
        (hSV _ _ _) (hSV _ _ _) _ _ (hP _ _ _) (hP _ _ _))
    · rw [sub_eq_zero]
      -- both are seen through the move of the filling inserted into
      let _ := sumOrder (Fin n₁) (Fin n₂)
      let _ := optionOrder (Fin n₂)
      obtain ⟨T, hT, hTV⟩ : ∃ T : ℝ → X ≃ₘ^∞⟮I, I⟯ X,
          IsFixingIsotopy T ∧ T 1 '' F₂.support ⊆ V :=
        ⟨_, hS _ _ (F₂.reindex (monoEquivOfFin _ rfl).toEquiv),
          Filling.support_reindex F₂ (monoEquivOfFin _ rfl).toEquiv ▸ hSV _ _ _⟩
      have hFV : T 1 '' F.support ⊆ V := (image_mono hins.support_subset).trans hTV
      obtain ⟨Q₂, hQ₂, hQ₂e⟩ := himage F₂ hT hTV
      obtain ⟨Q, hQ, -⟩ := himage F hT hFV
      have hre : ∀ {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
          (G : Filling oX (OrientedFramedLink.empty I X) L)
          (Q : Filling o (OrientedFramedLink.empty I' W) L) (d : κ → ℤ × ℤ)
          (v : ∀ i, A.space (L i) (d i)), T 1 '' G.support ⊆ V →
          IsImageUnder (g ∘ T 1) G.ball G.surface Q.ball Q.surface →
          (mk ⟨_, _, P _ _ (LabelledFilling.ofFilling G d v).filling,
            (LabelledFilling.ofFilling G d v).labelDegree,
            (LabelledFilling.ofFilling G d v).label⟩ :
              SkeinModule A o (OrientedFramedLink.empty I' W)) =
            mk (LabelledFilling.ofFilling Q d v) := fun G Q d v hGV hQ =>
        hindep (G.reindex (monoEquivOfFin _ rfl).toEquiv) _ _ _ T (hS _ _ _) hT (hSV _ _ _)
          ((Filling.support_reindex G (monoEquivOfFin _ rfl).toEquiv).symm ▸ hGV) _
          (Q.reindex (monoEquivOfFin _ rfl).toEquiv) (hP _ _ _)
          ⟨fun i => hQ.1 _, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩
      rw [hre F Q _ _ hFV hQ, hre F₂ Q₂ _ _ hTV hQ₂]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr
        ⟨n₁, n₂, L₁, L₂, K, D, Q₂, Q, d₁, d₂, v₁, v₂, IsInsertion.map hins (hQ₂e none) hQ₂ hQ
          (fun x hx => hgS hT x (hTV (mem_image_of_mem _ (F₂.image_subset_support none hx)))),
          rfl⟩))
  -- every class is the value on some filling
  have hzero : ∀ F : LabelledFilling A o (OrientedFramedLink.empty I' W), mk F = 0 := by
    rintro ⟨n, L, F, d, v⟩
    obtain ⟨G, hGV, hGF⟩ := hsurj n L F
    have h0 : Finsupp.single (⟨n, L, G, d, v⟩ : LabelledFilling A oX _) (1 : R) ∈
        skeinRelations A oX (OrientedFramedLink.empty I X) :=
      (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim (α := SkeinModule A oX _) _ _)
    have h1 := LinearMap.mem_ker.1 (hker h0)
    rw [hΨ, Finsupp.linearCombination_single, one_smul] at h1
    rw [← h1]
    exact (hindep G d v _ (fun _ => Diffeomorph.refl I X ∞) (hS _ _ _) IsFixingIsotopy.refl
      (hSV _ _ _) (by simpa using hGV) _ F (hP _ _ _) (by simpa using hGF)).symm
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | _ f =>
    induction f using Finsupp.induction_linear with
    | zero => rfl
    | add a b ha hb =>
      exact (Submodule.Quotient.mk_add _).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))
    | single F r =>
      rw [← Finsupp.smul_single_one F r, Submodule.Quotient.mk_smul]
      exact (congrArg (r • ·) (hzero F)).trans (smul_zero r)

end Lasagna

end
