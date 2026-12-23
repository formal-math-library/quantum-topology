/-
Bordisms joined by tubes.
-/
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.EuclideanDomain
import Canon.Lemmas.FurtherTheory.SurfaceBounds
import Canon.Lemmas.HandleCalculus.StandardBalls
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Components
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Connected
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Proofs.Balls
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Zigzag
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Bordisms joined by tubes

Take a ball out of each of two components of a bordism and join the two spheres by a tube.  The new
bordism has one component less.  So a property that connected bordisms have, and that passes from
the bordism with the tube to the one with the two balls, holds for every bordism with a point.

The tube is the coevaluation of the sphere `S`, a bent cylinder from the empty manifold to
`S ⊔ S.reverse`; the second ball is the first one turned to fill `S.reverse`.

## Main results

* `BordismB.tube_induction`: the induction principle.
* `BordismB.exists_isConnected`: there is a connected bordism between any two surfaces that are not
  both empty.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

section Coherence

variable {D : Type*} [Category D] [MonoidalCategory D] {S C C' N : D}

/-- Three vectors side by side, in two orders. -/
private theorem state_assoc (w : 𝟙_ D ⟶ C) (w' : 𝟙_ D ⟶ C') (f : 𝟙_ D ⟶ N) :
    (λ_ (𝟙_ D)).inv ≫ (((λ_ (𝟙_ D)).inv ≫ (w ⊗ₘ w')) ⊗ₘ f) ≫ (α_ C C' N).hom =
      (λ_ (𝟙_ D)).inv ≫ (w ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (w' ⊗ₘ f))) := by
  monoidal

/-- A vector with another one beside its image. -/
private theorem state_beside (t : 𝟙_ D ⟶ S) (g : S ⟶ C) (f : 𝟙_ D ⟶ N) :
    t ≫ (ρ_ S).inv ≫ (g ⊗ₘ f) = (λ_ (𝟙_ D)).inv ≫ ((t ≫ g) ⊗ₘ f) := by
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
    unitors_inv_equal]

/-- A vector beside a tube that ends on one side. -/
private theorem state_cut {S' : D} (b : 𝟙_ D ⟶ S) (c : S ⟶ 𝟙_ D) (t : 𝟙_ D ⟶ S ⊗ S') :
    (λ_ (𝟙_ D)).inv ≫ (b ⊗ₘ (t ≫ c ▷ S' ≫ (λ_ S').hom)) = t ≫ (c ≫ b) ▷ S' := by
  rw [tensorHom_def', ← leftUnitor_inv_naturality_assoc]
  simp

end Coherence

/-- The sphere as a closed manifold. -/
private abbrev Sph (m : ℕ) : ClosedOrientedManifold m := ClosedOrientedManifold.sphere m

variable {m : ℕ} {M N X : ClosedOrientedManifold m}
  {B : BordismB (empty m) (Sph m)}
  {κ : B.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- The ball with the opposite orientation, as a filling of the sphere with the opposite
orientation. -/
private def turnedBall (B : BordismB (empty m) (Sph m)) :
    BordismB (empty m) (Sph m).reverse :=
  B.reverse.bendIn.relabelOut (emptySum _) (preserves_emptySum _)

/-- The turned ball is a bent cylinder with a ball glued to its first end. -/
private theorem mk_turnedBall (B : BordismB (empty m) (Sph m)) :
    (Hom.mk (turnedBall B) : 𝟙_ (ClosedOrientedManifold m) ⟶ (Sph m).reverse) =
      η_ (Sph m) (Sph m).reverse ≫
        (Hom.mk B.reverse : Sph m ⟶ 𝟙_ (ClosedOrientedManifold m)) ▷ (Sph m).reverse ≫
          (λ_ (Sph m).reverse).hom := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_bendIn B.reverse
  have h2 : η_ (Sph m) (Sph m).reverse ≫
      (Hom.mk B.reverse : Sph m ⟶ 𝟙_ (ClosedOrientedManifold m)) ▷ (Sph m).reverse =
        Hom.mk B.reverse.bendIn := Hom.mk_comp_mk_eq_of_isGluing h
  rw [reassoc_of% h2]
  exact (Hom.mk_comp_ofDiffeo _ _ _).symm

/-- A connected bordism from the empty manifold begins with a turned ball. -/
private theorem exists_turnedBall_comp (hm : 0 < m) (hB : IsStandardBall B κ)
    (W : BordismB (empty m) N) [ConnectedSpace W.carrier] :
    ∃ V : BordismB (Sph m).reverse N, ConnectedSpace V.carrier ∧
      (Hom.mk (turnedBall B)).comp (Hom.mk V) = Hom.mk W := by
  obtain ⟨V, hV, h⟩ := exists_ball_comp hm hB W
  refine ⟨V.relabelIn (sphereReflection m).symm (preserves_sphereReflection m).diffeomorph_symm, hV,
    ?_⟩
  rw [← Hom.ofDiffeo_comp_mk, ← Hom.comp_assoc, turnedBall, Hom.mk_comp_ofDiffeo,
    Hom.mk_eq_mk (hB.reflect.equiv hB), h]

/-- Two connected bordisms joined by a connected one are connected. -/
private theorem connectedSpace_of_isGluing_sum {M A A' C C' : ClosedOrientedManifold m}
    {T : BordismB M (A.sum A')} {V : BordismB A C} {V' : BordismB A' C'} {Y : BordismB M (C.sum C')}
    {j₁ : T.carrier → Y.carrier} {j₂ : (V.sum V').carrier → Y.carrier}
    (h : IsGluing T (V.sum V') Y j₁ j₂) (a : A.carrier) (a' : A'.carrier) [ConnectedSpace T.carrier]
    [ConnectedSpace V.carrier] [ConnectedSpace V'.carrier] : ConnectedSpace Y.carrier := by
  have h₁ : IsPreconnected (Set.range (j₂ ∘ Sum.inl)) :=
    isPreconnected_range (h.continuous_right.comp continuous_inl)
  have h₂ : IsPreconnected (Set.range (j₂ ∘ Sum.inr)) :=
    isPreconnected_range (h.continuous_right.comp continuous_inr)
  have e₁ : j₁ (T.outEnd (Sum.inl a)) = j₂ (Sum.inl (V.inEnd a)) :=
    (h.eq_iff _ _).2 ⟨Sum.inl a, rfl, rfl⟩
  have e₂ : j₁ (T.outEnd (Sum.inr a')) = j₂ (Sum.inr (V'.inEnd a')) :=
    (h.eq_iff _ _).2 ⟨Sum.inr a', rfl, rfl⟩
  have hu₁ : IsPreconnected (Set.range j₁ ∪ Set.range (j₂ ∘ Sum.inl)) :=
    IsPreconnected.union (j₁ (T.outEnd (Sum.inl a))) (Set.mem_range_self _) ⟨_, e₁.symm⟩
      (isPreconnected_range h.continuous_left) h₁
  have hu₂ : IsPreconnected (Set.range j₁ ∪ Set.range (j₂ ∘ Sum.inl) ∪ Set.range (j₂ ∘ Sum.inr)) :=
    IsPreconnected.union (j₁ (T.outEnd (Sum.inr a'))) (Or.inl (Set.mem_range_self _))
      ⟨_, e₂.symm⟩ hu₁ h₂
  refine connectedSpace_iff_univ.2 ⟨⟨j₁ (T.outEnd (Sum.inl a)), trivial⟩, ?_⟩
  rwa [← Set.eq_univ_of_forall fun y => ?_]
  rcases h.range_union.symm.subset (Set.mem_univ y) with ⟨t, rfl⟩ | ⟨v | v, rfl⟩
  exacts [.inl (.inl ⟨t, rfl⟩), .inl (.inr ⟨v, rfl⟩), .inr ⟨v, rfl⟩]

/-- A property which connected bordisms have, and which a bordism with two balls has if it has the
property after the balls are replaced by a tube. -/
private structure IsTubeClosed (B : BordismB (empty m) (Sph m))
    (q : (𝟙_ (ClosedOrientedManifold m) ⟶ X) → Prop) : Prop where
  connected (W : BordismB (empty m) X) : ConnectedSpace W.carrier →
    q (Hom.mk W)
  tube (e : Sph m ⊗ (Sph m).reverse ⟶ X) : q (η_ (Sph m) (Sph m).reverse ≫ e) →
    q (((λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
      ((Hom.mk B : 𝟙_ (ClosedOrientedManifold m) ⟶ Sph m) ⊗ₘ
        (Hom.mk (turnedBall B) : 𝟙_ (ClosedOrientedManifold m) ⟶ (Sph m).reverse))) ≫ e)

/-- The property may be tested after a relabelling. -/
private theorem IsTubeClosed.comp {Y : ClosedOrientedManifold m}
    {q : (𝟙_ (ClosedOrientedManifold m) ⟶ Y) → Prop} (hq : IsTubeClosed B q) {φ : X ≅ Y}
    (hφ : IsGeometric φ) : IsTubeClosed B fun g : 𝟙_ (ClosedOrientedManifold m) ⟶ X =>
      q (g ≫ φ.hom) where
  connected W hW := by
    obtain ⟨d, hd, rfl⟩ := hφ
    have h := hq.connected (W.relabelOut d hd) hW
    rwa [← Hom.mk_comp_ofDiffeo W d hd] at h
  tube e he := by
    rw [Category.assoc]
    exact hq.tube _ (by rwa [Category.assoc] at he)

/-- **Tubes join a connected bordism to whatever is beside it.** -/
private theorem IsTubeClosed.beside (hm : 0 < m) (hB : IsStandardBall B κ) (n : ℕ) :
    ∀ {C X : ClosedOrientedManifold m} (W₁ : BordismB (empty m) C)
      [ConnectedSpace W₁.carrier] (W : BordismB (empty m) X)
      (F : Finset W.carrier), F.card ≤ n → (∀ z, ∃ x ∈ F, z ∈ connectedComponent x) →
      ∀ {q : (𝟙_ (ClosedOrientedManifold m) ⟶ C ⊗ X) → Prop}, IsTubeClosed B q →
        q ((λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
          ((Hom.mk W₁ : 𝟙_ (ClosedOrientedManifold m) ⟶ C) ⊗ₘ
            (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ X))) := by
  classical
  induction n with
  | zero =>
    intro C X W₁ _ W F hF hcov q hq
    have hW : IsEmpty W.carrier := ⟨fun z => by
      obtain ⟨x, hx, -⟩ := hcov z
      simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)] at hx⟩
    have h := hq.connected ((W₁.sum W).relabelIn (emptySum _).symm
      (preserves_symm _ (preserves_emptySum _)))
      ((Homeomorph.sumEmpty W₁.carrier W.carrier).symm.surjective.connectedSpace
        (Homeomorph.sumEmpty _ _).symm.continuous)
    rwa [← Hom.ofDiffeo_comp_mk] at h
  | succ n ih =>
    intro C X W₁ _ W F hF hcov q hq
    rcases F.eq_empty_or_nonempty with hF0 | ⟨x, hx⟩
    · exact ih W₁ W F (by simp [hF0]) hcov hq
    have : LocallyConnectedSpace W.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W.carrier
    have hU : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    obtain ⟨C', N, W', W'', φ, hφ, ⟨e'⟩, ⟨e''⟩, h⟩ := exists_parts W hU
    have : ConnectedSpace (connectedComponent x) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : ConnectedSpace W'.carrier := e'.symm.surjective.connectedSpace e'.symm.continuous
    obtain ⟨V, hV, hVb⟩ := exists_ball_comp hm hB W₁
    obtain ⟨V', hV', hVb'⟩ := exists_turnedBall_comp hm hB W'
    obtain ⟨Y, j₁, j₂, hY⟩ := exists_isGluing (cylinder (Sph m)).bendIn (V.sum V')
    have : NeZero m := ⟨hm.ne'⟩
    have : ConnectedSpace (Sph m).carrier := Manifold.connectedSpace_sphere m
    have : ConnectedSpace (cylinder (Sph m)).bendIn.carrier := connectedSpace_cylinder (M := Sph m)
    have : ConnectedSpace Y.carrier := connectedSpace_of_isGluing_sum hY
      (Classical.arbitrary (Sph m).carrier) (Classical.arbitrary (Sph m).carrier)
    let F' : Finset W''.carrier :=
      (F.subtype (· ∈ (connectedComponent x)ᶜ)).map e''.symm.toEquiv.toEmbedding
    have hF' : F'.card ≤ n := by
      have h1 : F'.card = (F.filter (· ∈ (connectedComponent x)ᶜ)).card :=
        (Finset.card_map _).trans (Finset.card_subtype _ _)
      have h2 := Finset.card_lt_card ((Finset.filter_ssubset (p := (· ∈ (connectedComponent x)ᶜ))).2
        ⟨x, hx, fun h => h mem_connectedComponent⟩)
      omega
    have hcov' : ∀ z, ∃ y ∈ F', z ∈ connectedComponent y := fun z => by
      obtain ⟨y, hy, hzy⟩ := hcov (e'' z).1
      have hyx : y ∈ (connectedComponent x)ᶜ := fun hyx =>
        (e'' z).2 ((connectedComponent_eq hyx).ge hzy)
      refine ⟨e''.symm ⟨y, hyx⟩, Finset.mem_map_of_mem _ (Finset.mem_subtype.2 hy), ?_⟩
      have h1 := e''.symm.continuous.image_connectedComponent_subset _
        (Set.mem_image_of_mem _ (mem_connectedComponent_subtype hU.compl hyx (e'' z).2 hzy))
      rwa [e''.symm_apply_apply] at h1
    have hq' := (hq.comp ((isGeometric_isoOfDiffeo φ hφ).whiskerLeft C)).comp
      (isGeometric_associator C C' N)
    have key := ih Y W'' F' hF' hcov' hq'
    have hY' : η_ (Sph m) (Sph m).reverse ≫ ((Hom.mk V : Sph m ⟶ C) ⊗ₘ
        (Hom.mk V' : (Sph m).reverse ⟶ C')) = Hom.mk Y := Hom.mk_comp_mk_eq_of_isGluing hY
    rw [← hY', ← state_beside] at key
    have h1 := hq'.tube _ key
    have h2 : ((λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
        ((Hom.mk B : 𝟙_ (ClosedOrientedManifold m) ⟶ Sph m) ⊗ₘ
          (Hom.mk (turnedBall B) : 𝟙_ (ClosedOrientedManifold m) ⟶ (Sph m).reverse))) ≫
        ((Hom.mk V : Sph m ⟶ C) ⊗ₘ (Hom.mk V' : (Sph m).reverse ⟶ C')) =
        (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
          ((Hom.mk W₁ : 𝟙_ (ClosedOrientedManifold m) ⟶ C) ⊗ₘ
            (Hom.mk W' : 𝟙_ (ClosedOrientedManifold m) ⟶ C')) := by
      rw [Category.assoc, tensorHom_comp_tensorHom]
      exact congrArg₂ (fun f g => (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ (f ⊗ₘ g)) hVb hVb'
    rw [state_beside, h2, Category.assoc _ _ (α_ C C' N).hom, state_assoc, whiskerLeftIso_hom,
      Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.assoc] at h1
    rwa [h]

/-- A property closed under tubes holds for every bordism from the empty manifold with a point. -/
private theorem IsTubeClosed.all (hm : 0 < m) (hB : IsStandardBall B κ)
    {q : (𝟙_ (ClosedOrientedManifold m) ⟶ X) → Prop} (hq : IsTubeClosed B q)
    (W : BordismB (empty m) X) (x : W.carrier) : q (Hom.mk W) := by
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W.carrier
  obtain ⟨C, N, W', W'', φ, hφ, ⟨e'⟩, -, h⟩ := exists_parts W
    (⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ : IsClopen (connectedComponent x))
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : ConnectedSpace W'.carrier := e'.symm.surjective.connectedSpace e'.symm.continuous
  have : LocallyConnectedSpace W''.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W''.carrier
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : W''.carrier => connectedComponent x)
    (fun x _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  have key := IsTubeClosed.beside hm hB F.card W' W'' F le_rfl (fun z => by
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ z))
    exact ⟨x, hx, hz⟩) (hq.comp (isGeometric_isoOfDiffeo φ hφ))
  rwa [h, ← Category.assoc]

/-- **Induction over tubes.**  A property of bordisms from `M` to `N`, one of which has a point,
holds for all of them if connected bordisms have it, and if a bordism with two balls has it as soon
as it has the property after the balls are replaced by a tube. -/
theorem tube_induction (hm : 0 < m) (hB : IsStandardBall B κ)
    (h : Nonempty M.carrier ∨ Nonempty N.carrier) {Q : (M ⟶ N) → Prop}
    (connected : ∀ f, Hom.IsConnected f → Q f)
    (tube : ∀ E : (Sph m ⊗ (Sph m).reverse) ⊗ M ⟶ N,
      Q ((λ_ M).inv ≫ (exactPairing (Sph m)).coevaluation' ▷ M ≫ E) →
        Q ((λ_ M).inv ≫ ((exactPairing (Sph m)).coevaluation' ≫
          ((Hom.mk B.reverse : Sph m ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
            (Hom.mk B : 𝟙_ (ClosedOrientedManifold m) ⟶ Sph m)) ▷ (Sph m).reverse) ▷ M ≫ E))
    (f : M ⟶ N) : Q f := by
  let E := tensorRightHomEquiv (𝟙_ (ClosedOrientedManifold m)) M M.reverse N
  have hE : ∀ V : BordismB M N, (λ_ M).inv ≫ E.symm (Hom.mk V.bendIn) = Hom.mk V := fun V =>
    (Iso.inv_comp_eq _).2 (Hom.mk_bendIn_comp V)
  have hq : IsTubeClosed B fun g : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse =>
      Q ((λ_ M).inv ≫ E.symm g) := by
    refine ⟨fun W' hW' => ?_, fun e he => ?_⟩
    · obtain ⟨V, hV⟩ := Hom.exists_rep ((λ_ M).inv ≫ E.symm (Hom.mk W'))
      have h := E.symm.injective ((cancel_epi (λ_ M).inv).1 ((hE V).trans hV))
      rw [← hV]
      exact connected _ ⟨V, rfl, (Hom.mk_eq_mk_iff.1 h).symm.connectedSpace⟩
    · rw [tensorRightHomEquiv_symm_naturality] at he ⊢
      rw [mk_turnedBall, state_cut]
      exact tube _ he
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rw [← hE]
  exact (h.elim (·.map W.inEnd) (·.map W.outEnd)).elim (hq.all hm hB W.bendIn)

/-- **Surfaces are joined by connected bordisms**, if one of them has a point. -/
theorem exists_isConnected {M N : ClosedOrientedManifold 2}
    (h : Nonempty M.carrier ∨ Nonempty N.carrier) : ∃ f : M ⟶ N, Hom.IsConnected f := by
  obtain ⟨B, κ, hB⟩ := HandleCalculus.exists_standardBall one_le_two
  obtain ⟨V⟩ := FurtherTheory.SurfaceBounds.nonempty_bordism M
  obtain ⟨V'⟩ := FurtherTheory.SurfaceBounds.nonempty_bordism N
  exact tube_induction (Q := fun _ => ∃ f : M ⟶ N, Hom.IsConnected f) two_pos hB h
    (fun f hf => ⟨f, hf⟩) (fun _ h => h) (Hom.mk (glue V.reverse V'))

end BordismB
