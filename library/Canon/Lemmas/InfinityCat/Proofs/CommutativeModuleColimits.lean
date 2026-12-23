import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.ObjectsOverUnderlying
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.Proofs.InvertibleLegs
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits in the fibres of a module over a symmetric monoidal infinity-category

A diagram in a fibre of a module `(s, r)` over `q` with constant image in `q` has a cocone whose
image in `q` has invertible legs and which stays a colimit cocone after every transport to the
underlying infinity-category, when constant cocones of its shape are colimit cocones and the
action preserves the colimit in the module variable.  Such cocones are colimit cocones in their
fibres, and transports keep them: a map to the empty set is a composite of maps that send one
point to the marked one (Lurie, *Higher topos theory*, Proposition 4.3.1.10, and *Higher algebra*,
Proposition 3.2.3.1).

## Main results

* `InfinityCat.IsCommutativeModule.IsTransportedColimit`
* `InfinityCat.IsCommutativeModule.IsTransportedColimit.isColimitCocone`
* `InfinityCat.IsCommutativeModule.IsTransportedColimit.transport`
* `InfinityCat.IsPresentableCommutativeModule.actPreserves`
* `InfinityCat.IsCommutativeModule.exists_isTransportedColimit`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {V M L : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace MarkedFin

/-- The map that sends the points of a set to the marked point and the others to the base
point. -/
abbrev markPoints {m : ℕ} (A : Finset (Fin m)) : of.{u} (ι := Unit) m ⟶ of 0 :=
  fun i => if i ∈ A then MarkedPos.marked () else MarkedPos.base

/-- Every map to the empty set is one of these. -/
theorem exists_eq_markPoints {m : ℕ} (φ : of.{u} (ι := Unit) m ⟶ of 0) :
    ∃ A, φ = markPoints A := by
  classical
  refine ⟨Finset.univ.filter fun i : Fin m => φ i = MarkedPos.marked (), funext fun i => ?_⟩
  rcases h : φ i with _ | ⟨⟩ | l
  · simp [markPoints, h]
  · simp [markPoints, h]
  · exact l.elim0

end MarkedFin

/-- Edges with one underlying simplex may be replaced by one another. -/
theorem forall_edge_of_edge_eq {S : SSet.{u}} {a b : S _⦋0⦌} (f g : Edge a b)
    {P : ∀ {a b : S _⦋0⦌}, Edge a b → Edge a b → Prop} (h : P f g) {a' b' : S _⦋0⦌}
    (f' g' : Edge a' b') (hf : f'.edge = f.edge) (hg : g'.edge = g.edge) : P f' g' := by
  obtain rfl : a' = a := by rw [← f.src_eq, ← f'.src_eq, hf]
  obtain rfl : b' = b := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  rwa [Edge.ext hf, Edge.ext hg]

/-- Through the cut functor the inclusion of the vertex `0` of `[1]` sends the point to the
marked one. -/
theorem cut_map_edgeOf_δ_one :
    ((NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).map NMarked.cut.{u}).edge =
      (nerve.edgeMk MarkedFin.markOne.{u}).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  funext i
  change MarkedFin.cutPos _ _ = MarkedPos.marked ()
  rw [MarkedFin.cutPos]
  split
  next d _ => exact Fin.elim0 (d 0)
  next =>
    refine if_pos (le_of_eq ?_)
    refine Fin.ext ?_
    change (((1 : Fin 2).succAbove (Fin.last 0) : Fin 2) : ℕ) = _
    exact (Fin.val_eq_zero _).symm

/-- Through the cut functor the inclusion of the vertex `1` of `[1]` forgets the point. -/
theorem cut_map_edgeOf_δ_zero :
    ((NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).map NMarked.cut.{u}).edge =
      (nerve.edgeMk (MarkedFin.forgetPoints 1)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  funext i
  change MarkedFin.cutPos _ _ = MarkedPos.base
  rw [MarkedFin.cutPos]
  split
  next d _ => exact Fin.elim0 (d 0)
  next =>
    refine if_neg fun hle => ?_
    have h : (((0 : Fin 2).succAbove (Fin.last 0) : Fin 2) : ℕ) ≤ _ := hle
    exact absurd (h.trans_eq (Fin.val_eq_zero _)) (by decide)

namespace IsCommutativeModule

variable (h : IsCommutativeModule q s r)

include h

/-- The map to the algebra over the sets with a marked point preserves coCartesian edges. -/
theorem isCoCartesianEdge_lift (e : M _⦋1⦌) (he : IsCoCartesianEdge s e) :
    IsCoCartesianEdge (pullback.snd q NMarked.collapse) (h.toAlgebraOver.app _ e) :=
  h.isCoCartesianEdge_toAlgebraOver e (h.toAlgebraOver_snd.symm ▸ he)

/-- The image of a fibre of the module in the algebra over the sets with a marked point. -/
noncomputable abbrev algebraPart (v : (NMarked.{u} Unit) _⦋0⦌) :
    (fibre s v : SSet.{u}) ⟶ fibre (pullback.snd q NMarked.collapse) v :=
  fibreMap h.toAlgebraOver h.toAlgebraOver_snd v

/-- The fibres of the algebra over the sets with a marked point are quasicategories. -/
theorem quasicategory_fibre_algebra (v : (NMarked.{u} Unit) _⦋0⦌) :
    Quasicategory (fibre (pullback.snd q (NMarked.collapse (ι := Unit))) v : SSet.{u}) :=
  have := (h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit)))).1
  quasicategory_fibre _ _

/-- The fibres of the module are quasicategories. -/
theorem quasicategory_fibre_module (v : (NMarked.{u} Unit) _⦋0⦌) :
    Quasicategory (fibre s v : SSet.{u}) :=
  have := h.isCoCartesianFibration.1
  quasicategory_fibre _ _

/-- The Segal equivalence, with values in the algebra over the sets with a marked point. -/
theorem exists_segal_lift (n : ℕ) :
    ∃ F : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
      IsAssociatedFunctor s (nerve.edgeMk (MarkedFin.forgetPoints.{u} n)) F ∧
        IsCategoricalEquivalence_o (lift (h.algebraPart (NMarked.pt n)) F) := by
  have := h.quasicategory_fibre_algebra
  have := h.quasicategory_fibre_module
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun v => quasicategory_fibre q v
  obtain ⟨F, hF, hE⟩ := h.segal n
  have hE' := (isEquivalence_iff_isCategoricalEquivalence _).1 hE
  let sq := IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit))
  let i := fibreIsoOfIsPullback sq (NMarked.pt.{u} n)
  have hi : lift (h.algebraPart (NMarked.pt n)) F =
      lift (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n)) F ≫ i.inv ▷ _ := by
    rw [lift_whiskerRight]
    congr 1
    rw [Iso.eq_comp_inv, ← cancel_mono (fibre q _).ι, Category.assoc,
      fibreIsoOfIsPullback_hom_ι, ← Category.assoc, algebraPart, fibreMap, Subcomplex.lift_ι,
      Category.assoc, pullback.lift_fst, fibreMapOver, Subcomplex.lift_ι]
  exact ⟨F, hF, hi ▸ hE'.comp (isCategoricalEquivalence_of_isIso _)⟩

/-- A cocone in a fibre of the module whose image in the algebra has invertible legs and which
every transport to the underlying infinity-category makes a colimit cocone. -/
structure IsTransportedColimit {v : (NMarked.{u} Unit) _⦋0⦌}
    (c : L ⊗ Δ[1] ⟶ (fibre s v : SSet.{u})) (x : (fibre s v : SSet.{u}) _⦋0⦌) : Prop where
  /-- It is a cocone. -/
  ι₁_comp : ι₁ ≫ c = SSet.const x
  /-- Its image in the algebra has invertible legs. -/
  legs : HasInvertibleLegs (c ≫ h.algebraPart v)
  /-- Its transports to the underlying infinity-category are colimit cocones. -/
  colimit : ∀ (f : Edge v (NMarked.pt 0)) H, IsAssociatedFunctor s f H →
    IsColimitCocone (c ≫ H) (H.app _ x)

/-- Transports along `φ` make colimit cocones of the cocones with invertible legs in the algebra
which forgetting the points makes colimit cocones. -/
abbrev ToColimit (L : SSet.{u}) {m : ℕ} (φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of 0) :
    Prop :=
  ∀ (c : L ⊗ Δ[1] ⟶ (fibre s (NMarked.pt m) : SSet.{u}))
    (x : (fibre s (NMarked.pt m) : SSet.{u}) _⦋0⦌), ι₁ ≫ c = SSet.const x →
    HasInvertibleLegs (c ≫ h.algebraPart (NMarked.pt m)) →
    (∀ F, IsAssociatedFunctor s (nerve.edgeMk (MarkedFin.forgetPoints.{u} m)) F →
      IsColimitCocone (c ≫ F) (F.app _ x)) →
    ∀ H, IsAssociatedFunctor s (nerve.edgeMk φ) H → IsColimitCocone (c ≫ H) (H.app _ x)

variable {h}

/-- Transports keep invertible legs in the algebra. -/
theorem hasInvertibleLegs_transport {v w : (NMarked.{u} Unit) _⦋0⦌} {g : Edge v w}
    {G : (fibre s v : SSet.{u}) ⟶ fibre s w} (hG : IsAssociatedFunctor s g G)
    {c : L ⊗ Δ[1] ⟶ (fibre s v : SSet.{u})} (hc : HasInvertibleLegs (c ≫ h.algebraPart v)) :
    HasInvertibleLegs ((c ≫ G) ≫ h.algebraPart w) := by
  have hπ := h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit)))
  obtain ⟨Gπ, hGπ⟩ := hπ.exists_isAssociatedFunctor g
  obtain ⟨K, hK⟩ := (@areNaturallyEquivalent_iff _ _ (h.quasicategory_fibre_algebra w) _ _).1
    (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hπ _ h.toAlgebraOver_snd
      h.isCoCartesianEdge_lift hG hGπ)
  have := h.quasicategory_fibre_algebra w
  rw [Category.assoc]
  refine HasInvertibleLegs.comp_of_areEquivalentMaps ?_ (AreEquivalentMaps.of_homotopy K hK)
  exact (congrArg HasInvertibleLegs (Category.assoc c (h.algebraPart v) Gπ)).mp (hc.comp Gπ)

/-- Associated functors of composites make colimit cocones together with the composites. -/
theorem isColimitCocone_transport_comp {a b d : MarkedFin.{u} Unit} {g : a ⟶ b} {g' : b ⟶ d}
    {G : (fibre s (nerveEquiv.symm a) : SSet.{u}) ⟶ fibre s (nerveEquiv.symm b)}
    {G' : (fibre s (nerveEquiv.symm b) : SSet.{u}) ⟶ fibre s (nerveEquiv.symm d)}
    {H : (fibre s (nerveEquiv.symm a) : SSet.{u}) ⟶ fibre s (nerveEquiv.symm d)}
    (hH : IsAssociatedFunctor s (nerve.edgeMk (g ≫ g')) H)
    (hG : IsAssociatedFunctor s (nerve.edgeMk g) G)
    (hG' : IsAssociatedFunctor s (nerve.edgeMk g') G')
    {c : L ⊗ Δ[1] ⟶ (fibre s (nerveEquiv.symm a) : SSet.{u})}
    {x : (fibre s (nerveEquiv.symm a) : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) :
    IsColimitCocone (c ≫ H) (H.app _ x) ↔
      IsColimitCocone ((c ≫ G) ≫ G') (G'.app _ (G.app _ x)) := by
  rw [Category.assoc]
  exact (@isColimitCocone_comp_iff_of_areEquivalentMaps _ _ _ (h.quasicategory_fibre_module _) _ _
    (IsAssociatedFunctor.areEquivalentMaps_comp h.isCoCartesianFibration hG hG' hH).symm _ _ hx)

/-- A map after one whose composite with forgetting the points is good. -/
theorem toColimit_comp {m n : ℕ} (g : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n)
    (hg : h.ToColimit L (g ≫ MarkedFin.forgetPoints.{u} n))
    {φ : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0} (hφ : h.ToColimit L φ) :
    h.ToColimit L (g ≫ φ) := by
  intro c x hx hc hcF H hH
  obtain ⟨G, hG⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor (nerve.edgeMk g)
  obtain ⟨G', hG'⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor (nerve.edgeMk φ)
  refine (isColimitCocone_transport_comp (h := h) hH hG hG' hx).2 (hφ (c ≫ G) _ ?_
    (hasInvertibleLegs_transport hG hc) (fun F hF => ?_) G' hG')
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) hx).trans (SSet.const_comp _ _))
  · obtain ⟨K, hK⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor
      (nerve.edgeMk (g ≫ MarkedFin.forgetPoints.{u} n))
    exact (isColimitCocone_transport_comp (h := h) hK hG hF hx).1 (hg c x hx hc hcF K hK)

variable (hA : h.ToColimit L MarkedFin.markOne.{u})

include hA

/-- All transports to the empty set make colimit cocones. -/
theorem toColimit {m : ℕ} (φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of 0) :
    h.ToColimit L φ := by
  classical
  have hforget : ∀ k, h.ToColimit L (MarkedFin.forgetPoints.{u} k) :=
    fun k c x _ _ hcF H hH => hcF H hH
  have hsingle : ∀ i : Fin m, h.ToColimit L (MarkedFin.markPoints.{u} {i}) := fun i => by
    let g : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of 1 :=
      fun j => if j = i then MarkedPos.elem 0 else MarkedPos.base
    rw [show MarkedFin.markPoints.{u} {i} = g ≫ MarkedFin.markOne.{u} from funext fun j => by
      by_cases hj : j = i <;> simp [g, MarkedFin.comp_apply, MarkedPos.bind, hj]]
    refine toColimit_comp g ?_ hA
    rw [show g ≫ MarkedFin.forgetPoints.{u} 1 = MarkedFin.forgetPoints.{u} m from funext fun j => by
      by_cases hj : j = i <;> simp [g, MarkedFin.comp_apply, MarkedPos.bind, hj]]
    exact hforget m
  obtain ⟨A, rfl⟩ := MarkedFin.exists_eq_markPoints φ
  induction A using Finset.induction_on with
  | empty =>
    rw [show MarkedFin.markPoints.{u} (∅ : Finset (Fin m)) = MarkedFin.forgetPoints.{u} m from
      funext fun j => by simp]
    exact hforget m
  | insert i B _ ih =>
    let g : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of m :=
      fun j => if j = i then MarkedPos.marked () else MarkedPos.elem j
    rw [show MarkedFin.markPoints.{u} (insert i B) = g ≫ MarkedFin.markPoints.{u} B from
      funext fun j => by
      by_cases hj : j = i
      · simp [g, MarkedFin.comp_apply, MarkedPos.bind, hj]
      · rw [MarkedFin.comp_apply, show g j = MarkedPos.elem j from if_neg hj]
        exact if_congr (by
          simp only [Finset.mem_insert]
          exact or_iff_right hj) rfl rfl]
    refine toColimit_comp g ?_ ih
    rw [show g ≫ MarkedFin.forgetPoints.{u} m = MarkedFin.markPoints.{u} {i} from
      funext fun j => by
      by_cases hj : j = i <;> simp [g, MarkedFin.comp_apply, MarkedPos.bind, hj]]
    exact hsingle i

/-- A cocone with invertible legs in the algebra is transported to colimit cocones as soon as
forgetting the points makes it one. -/
theorem IsTransportedColimit.of_forget {m : ℕ}
    {c : L ⊗ Δ[1] ⟶ (fibre s (NMarked.pt m) : SSet.{u})}
    {x : (fibre s (NMarked.pt m) : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x)
    (hc : HasInvertibleLegs (c ≫ h.algebraPart (NMarked.pt m)))
    (hcF : ∀ F, IsAssociatedFunctor s (nerve.edgeMk (MarkedFin.forgetPoints.{u} m)) F →
      IsColimitCocone (c ≫ F) (F.app _ x)) : h.IsTransportedColimit c x where
  ι₁_comp := hx
  legs := hc
  colimit f H hH := by
    obtain ⟨φ, rfl⟩ : ∃ φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of 0,
        f = nerve.edgeMk φ := ⟨nerve.homEquiv f, (nerve.homEquiv.symm_apply_apply f).symm⟩
    exact toColimit hA φ c x hx hc hcF H hH

omit hA

/-- **Transports keep the cocones.** -/
theorem IsTransportedColimit.transport {v w : (NMarked.{u} Unit) _⦋0⦌}
    {c : L ⊗ Δ[1] ⟶ (fibre s v : SSet.{u})} {x : (fibre s v : SSet.{u}) _⦋0⦌}
    (hc : h.IsTransportedColimit c x) {g : Edge v w} {G : (fibre s v : SSet.{u}) ⟶ fibre s w}
    (hG : IsAssociatedFunctor s g G) : h.IsTransportedColimit (c ≫ G) (G.app _ x) where
  ι₁_comp := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ G) hc.ι₁_comp).trans (SSet.const_comp _ _))
  legs := hasInvertibleLegs_transport hG hc.legs
  colimit f H hH := by
    obtain ⟨m, rfl⟩ : ∃ m, v = NMarked.pt m :=
      ⟨(nerveEquiv v).down, (nerveEquiv.symm_apply_apply v).symm⟩
    obtain ⟨n, rfl⟩ : ∃ n, w = NMarked.pt n :=
      ⟨(nerveEquiv w).down, (nerveEquiv.symm_apply_apply w).symm⟩
    obtain ⟨a, rfl⟩ : ∃ a : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n, g = nerve.edgeMk a :=
      ⟨nerve.homEquiv g, (nerve.homEquiv.symm_apply_apply g).symm⟩
    obtain ⟨b, rfl⟩ : ∃ b : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0, f = nerve.edgeMk b :=
      ⟨nerve.homEquiv f, (nerve.homEquiv.symm_apply_apply f).symm⟩
    obtain ⟨K, hK⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor (nerve.edgeMk (a ≫ b))
    exact (isColimitCocone_transport_comp (h := h) hK hG hH hc.ι₁_comp).1 (hc.colimit _ K hK)

variable (hconst : ∀ (W : SSet.{u}) [Quasicategory W] (w : W _⦋0⦌),
  IsColimitCocone (SSet.const w : L ⊗ Δ[1] ⟶ W) w)

include hconst

/-- **The cocones are colimit cocones in their fibres.** -/
theorem IsTransportedColimit.isColimitCocone {v : (NMarked.{u} Unit) _⦋0⦌}
    {c : L ⊗ Δ[1] ⟶ (fibre s v : SSet.{u})} {x : (fibre s v : SSet.{u}) _⦋0⦌}
    (hc : h.IsTransportedColimit c x) : IsColimitCocone c x := by
  obtain ⟨m, rfl⟩ : ∃ m, v = NMarked.pt m :=
    ⟨(nerveEquiv v).down, (nerveEquiv.symm_apply_apply v).symm⟩
  obtain ⟨F, hF, hE⟩ := h.exists_segal_lift m
  have := h.quasicategory_fibre_algebra
  have := h.quasicategory_fibre_module
  refine IsColimitCocone.of_components hE hc.ι₁_comp ?_ ?_
  · rw [lift_fst]
    exact hc.legs.isColimitCocone hconst
      (by rw [← Category.assoc, hc.ι₁_comp, SSet.const_comp])
  · rw [lift_snd]
    exact hc.colimit _ F hF

include hA

omit hconst in
/-- **A diagram with constant image in the algebra has such a cocone.** -/
theorem exists_isTransportedColimit
    (hU : HasColimitsOfShape L (fibre s (NMarked.pt 0) : SSet.{u}))
    {v : (NMarked.{u} Unit) _⦋0⦌} (d : L ⟶ (fibre s v : SSet.{u}))
    {b : (fibre (pullback.snd q NMarked.collapse) v : SSet.{u}) _⦋0⦌}
    (hd : d ≫ h.algebraPart v = SSet.const b) :
    ∃ c x, ι₀ ≫ c = d ∧ h.IsTransportedColimit c x := by
  obtain ⟨m, rfl⟩ : ∃ m, v = NMarked.pt m :=
    ⟨(nerveEquiv v).down, (nerveEquiv.symm_apply_apply v).symm⟩
  obtain ⟨F, hF, hE⟩ := h.exists_segal_lift m
  have := h.quasicategory_fibre_algebra
  have := h.quasicategory_fibre_module
  obtain ⟨k, y, hk₀, hk⟩ := hU (d ≫ F)
  obtain ⟨c, x, hc₀, hc₁, hfst, hsnd⟩ := exists_cocone_of_components hE d
    (by rw [lift_fst]; exact hd) (by rw [lift_snd]; exact hk₀) hk
  rw [lift_fst] at hfst
  rw [lift_snd] at hsnd
  refine ⟨c, x, hc₀, IsTransportedColimit.of_forget hA hc₁ ?_ fun G hG => ?_⟩
  · have h₁ := HasInvertibleLegs.comp_of_areEquivalentMaps (a := 𝟙 (L ⊗ Δ[1] : SSet.{u}))
      (by rw [Category.id_comp]; exact HasInvertibleLegs.const b) hfst
    rwa [Category.id_comp] at h₁
  · obtain ⟨T, hT, hT₀, hT₁⟩ := hG
    exact (@isColimitCocone_comp_iff_of_areEquivalentMaps _ _ _ (h.quasicategory_fibre_module _)
      _ _ ((Category.id_comp F) ▸
      (hF.areEquivalentMaps_of_transformation h.isCoCartesianFibration hT (a := 𝟙 _)
        (hT₀.trans (Category.id_comp _).symm) hT₁).symm) _ _ hc₁).1 hsnd

end IsCommutativeModule

/-- In a presentably left tensored infinity-category the transport along `0 ↦ 0` from `[1]` to
`[0]` makes a colimit cocone out of a cocone with invertible legs in the algebra which the
transport along `0 ↦ 1` makes a colimit cocone. -/
theorem IsPresentablyLeftTensored.isColimitCocone_act {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} (hp : IsPresentablyLeftTensored.{w} p r) (hLs : ∀ n, Small.{w} (L.obj n))
    {D : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hD : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) D)
    {c : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u})}
    {x : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x) (hc : HasInvertibleLegs (c ≫ fibreMap r rfl _))
    {F₀ : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF₀ : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) F₀)
    (hcF : IsColimitCocone (c ≫ F₀) (F₀.app _ x)) : IsColimitCocone (c ≫ D) (D.app _ x) := by
  obtain ⟨hleft, ⟨_, hX⟩, hT⟩ := hp
  have := hleft.isCoCartesianFibration.1
  have := hleft.isDeltaMonoidal.isCoCartesianFibration.1
  have := fun v => quasicategory_fibre (r ≫ p) v
  have := fun v => quasicategory_fibre p v
  obtain ⟨F, hF, hE⟩ := hleft.segal 1
  have hF' : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) F := by
    rw [show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) from
      SimplexCategory.eq_const_of_zero _]
    exact hF
  obtain ⟨_, _, I, hI, -⟩ := id hE
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 hI
  have hDT : AreEquivalentMaps (lift (fibreMap r rfl _) F ≫ I ≫ D) D := by
    have h' := (AreEquivalentMaps.of_homotopy H hH).postcomp D
    rw [Category.id_comp, Category.assoc] at h'
    exact h'.symm
  obtain ⟨-, h₂⟩ := hT (I ≫ D)
    ⟨F, D, hF', hD, areNaturallyEquivalent_of_areEquivalentMaps hDT.symm⟩
  obtain ⟨T, hT', hT₀, hT₁⟩ := hF₀
  have hcol : IsColimitCocone (c ≫ F) (F.app _ x) :=
    (isColimitCocone_comp_iff_of_areEquivalentMaps ((Category.id_comp F) ▸
      (hF'.areEquivalentMaps_of_transformation hleft.isCoCartesianFibration hT' (a := 𝟙 _)
        (hT₀.trans (Category.id_comp _).symm) hT₁)) hx).1 hcF
  refine (isColimitCocone_comp_iff_of_areEquivalentMaps hDT hx).1 ?_
  rw [← Category.assoc, comp_lift]
  refine hc.isColimitCocone_lift ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hx).trans (SSet.const_comp _ _))) hcol.1 (I ≫ D) ?_
  refine (congrArg (IsColimitCocone _) ?_).mp
    ((preservesSmallColimits_iff _).1 (h₂ ((fibreMap r rfl _).app _ x)) L hLs _ _ hcol)
  have hz : ∀ a b, (lift (SSet.const a) (𝟙 _) : (tensoredUnderlying p r : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u}) ⊗ _).app _ b = (a, b) :=
    fun a b => Prod.ext (by exact app_vertex_const a b) rfl
  exact congrArg ((I ≫ D).app _) (hz _ _)

/-- The comparison of the algebra over the sets with a marked point and of the underlying
monoidal infinity-category, on the images of a cocone. -/
theorem hasInvertibleLegs_restriction (h : IsCommutativeModule q s r)
    (hsq : IsPullback (pullback.fst s NMarked.cut)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) s
      NMarked.cut)
    (v : (NDelta.{u} 1) _⦋0⦌)
    {c : L ⊗ Δ[1] ⟶ (fibre s (NMarked.cut.app _ v) : SSet.{u})}
    (hc : HasInvertibleLegs (c ≫ h.algebraPart (NMarked.cut.app _ v))) :
    HasInvertibleLegs ((c ≫ (fibreIsoOfIsPullback hsq v).inv) ≫
      fibreMap (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) rfl v) := by
  have hv : (fibre (pullback.snd q NMarked.collapse) (NMarked.cut.app _ v)).ι ≫
      pullback.fst _ _ ≫ q = SSet.const ((NDelta.cut.{u} 1).app _ v) := by
    rw [pullback.condition, ← Category.assoc, fibre_ι_comp, SSet.const_comp,
      ← CategoryTheory.comp_apply, ← NatTrans.comp_app, NMarked.cut_collapse]
  let Φ : (fibre (pullback.snd q NMarked.collapse) (NMarked.cut.app _ v) : SSet.{u}) ⟶
      (fibre (associativeMonoidal q) v : SSet.{u}) :=
    Subcomplex.lift (pullback.lift ((fibre _ _).ι ≫ pullback.fst _ _) (SSet.const v)
      (by rw [Category.assoc, hv, SSet.const_comp]))
      (range_le_fibre _ v _ (pullback.lift_snd _ _ _))
  have hΦ : h.algebraPart _ ≫ Φ = (fibreIsoOfIsPullback hsq v).inv ≫
      fibreMap (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) rfl v := by
    rw [← cancel_mono (fibre (associativeMonoidal q) v).ι]
    simp only [Category.assoc, fibreMap, Φ, Subcomplex.lift_ι]
    have hr₁ : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ r := pullback.lift_fst _ _ _
    have hr₂ : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ pullback.snd _ _ =
        pullback.snd s NMarked.cut := pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι_assoc]
      rw [hr₁, reassoc_of% (fibreIsoOfIsPullback_inv_ι hsq v)]
    · simp only [Category.assoc, pullback.lift_snd, SSet.comp_const]
      rw [hr₂]
      exact ((congrArg ((fibreIsoOfIsPullback hsq v).inv ≫ ·) ((congrArg _ hr₂.symm).trans
        (fibre_ι_comp (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫
          associativeMonoidal q) v))).trans (SSet.comp_const _ _)).symm
  have h' := hc.comp Φ
  rw [Category.assoc, hΦ, ← Category.assoc] at h'
  exact h'

/-- **The action of a module in presentable infinity-categories** makes colimit cocones out of
cocones with invertible legs in the algebra, over small shapes. -/
theorem IsPresentableCommutativeModule.actPreserves
    (hM : IsPresentableCommutativeModule.{w} q s r) (h : IsCommutativeModule q s r)
    (hLs : ∀ n, Small.{w} (L.obj n)) : h.ToColimit L MarkedFin.markOne.{u} := by
  obtain ⟨_, hleft⟩ := hM
  let r' := commutativeModuleRestrictionToMonoidal q s r h.comp_eq
  let p' := associativeMonoidal q
  have hsq : IsPullback (pullback.fst s NMarked.cut) (r' ≫ p') s NMarked.cut := by
    rw [show r' ≫ p' = pullback.snd s NMarked.cut from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  let δ₁ := NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))
  let δ₀ := NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))
  intro c x hx hc hcF H hH
  refine forall_edge_of_edge_eq (δ₁.map NMarked.cut) (δ₀.map NMarked.cut)
    (P := fun {a b} f g => ∀ (c : L ⊗ Δ[1] ⟶ (fibre s a : SSet.{u}))
      (x : (fibre s a : SSet.{u}) _⦋0⦌), ι₁ ≫ c = SSet.const x →
      HasInvertibleLegs (c ≫ h.algebraPart a) →
      (∀ F, IsAssociatedFunctor s g F → IsColimitCocone (c ≫ F) (F.app _ x)) →
      ∀ H, IsAssociatedFunctor s f H → IsColimitCocone (c ≫ H) (H.app _ x))
    ?_ (nerve.edgeMk MarkedFin.markOne.{u}) (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1))
    cut_map_edgeOf_δ_one.symm cut_map_edgeOf_δ_zero.symm c x hx hc hcF H hH
  clear! c
  intro c x hx hc hcF H hH
  let e := fun v => fibreIsoOfIsPullback hsq v
  let one : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋1⦌
  obtain ⟨G₀, hG₀⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor (δ₀.map NMarked.cut)
  have hcol := (isColimitCocone_comp_iso_iff (e (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).inv _ _).2
    (hcF G₀ hG₀)
  have hD := hleft.isColimitCocone_act hLs (hH.of_isPullback hsq δ₁) (c := c ≫ (e one).inv)
    (x := (e one).inv.app _ x)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e one).inv) hx).trans
      (SSet.const_comp _ _)))
    (hasInvertibleLegs_restriction h hsq one hc) (hG₀.of_isPullback hsq δ₀)
    (by simpa [e, one] using hcol)
  have h' := (isColimitCocone_comp_iso_iff (e _).hom _ _).2 hD
  simpa [e, one] using h'

end InfinityCat
