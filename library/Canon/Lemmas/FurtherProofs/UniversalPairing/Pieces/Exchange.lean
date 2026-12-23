/-
Exchange of a part of a space that looks the same from the surface where it is glued on.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount

/-!
# Exchange of a part of a union

A space `C` is the union of `O` and `B` along `S`, so that flat bundles on `O` and `B` which agree
on `S` are the restrictions of one bundle on `C`.  Let `C'` be the union of `O'` and the same `B`
along `S`, and let the classes of the paths in `O` between points of `S` correspond to those in
`O'`, so that paths in `S` correspond to themselves.  Then `C` and `C'` have the same fundamental
group, by an isomorphism over the fundamental group of `B`, and flat bundles on `C` and `C'` that
agree on `B` and have the same values on corresponding paths in `O` and `O'` have the same holonomy.

## Main definitions

* `UniversalPairing.ArcEquiv`: a correspondence of the path classes between points of `S`.
* `UniversalPairing.IsFlatUnion`: flat bundles on the union are pairs of bundles.

## Main results

* `UniversalPairing.IsFlatUnion.exists_exchange`: the isomorphism of the fundamental groups.
-/

open CategoryTheory Function

noncomputable section

namespace UniversalPairing

variable {S O O' B C C' : Type} [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace O']
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace C'] {G : Type*} [Group G]

/-- The class of a path in the fundamental groupoid. -/
abbrev pathArrow {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  FundamentalGroupoid.fromPath (.mk p)

theorem pathArrow_trans {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path a b)
    (q : Path b c) : pathArrow (p.trans q) = pathArrow p ≫ pathArrow q :=
  rfl

theorem pathArrow_eq {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : pathArrow p = pathArrow q :=
  congrArg FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.eq.2 h)

/-- The transport along a path class. -/
def arrowValue (ρ : PathTransport C G) {a b : C} (p : FundamentalGroupoid.mk a ⟶ .mk b) : G :=
  Quotient.lift (fun γ : Path a b => ρ.toFun γ) (fun _ _ h => ρ.map_homotopic h) p

@[simp]
theorem arrowValue_pathArrow (ρ : PathTransport C G) {a b : C} (γ : Path a b) :
    arrowValue ρ (pathArrow γ) = ρ.toFun γ :=
  rfl

theorem arrowValue_comp (ρ : PathTransport C G) {a b c : C} (p : FundamentalGroupoid.mk a ⟶ .mk b)
    (q : FundamentalGroupoid.mk b ⟶ .mk c) :
    arrowValue ρ (p ≫ q) = arrowValue ρ p * arrowValue ρ q := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact ρ.map_trans p q

/-- **Parts that look the same from the surface**: the path classes between points of the surface
correspond, and those of paths in the surface correspond to themselves. -/
structure ArcEquiv (σ : C(S, O)) (σ' : C(S, O')) where
  /-- The correspondence. -/
  toEquiv (s t : S) : (FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)) ≃
    (FundamentalGroupoid.mk (σ' s) ⟶ .mk (σ' t))
  map_comp {s t u : S} (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t))
    (q : FundamentalGroupoid.mk (σ t) ⟶ .mk (σ u)) :
    toEquiv s u (p ≫ q) = toEquiv s t p ≫ toEquiv t u q
  map_boundary {s t : S} (β : Path s t) :
    toEquiv s t (pathArrow (β.map σ.continuous)) = pathArrow (β.map σ'.continuous)

namespace ArcEquiv

variable {σ : C(S, O)} {σ' : C(S, O')}

/-- The inverse correspondence. -/
def symm (φ : ArcEquiv σ σ') : ArcEquiv σ' σ where
  toEquiv s t := (φ.toEquiv s t).symm
  map_comp p q := by
    rw [Equiv.symm_apply_eq, φ.map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_boundary β := (φ.toEquiv _ _).symm_apply_eq.2 (φ.map_boundary β).symm

/-- Bundles with the same transport along corresponding paths. -/
def SameMark (φ : ArcEquiv σ σ') (ρ : PathTransport O G) (ρ' : PathTransport O' G) : Prop :=
  ∀ s t (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)),
    arrowValue ρ p = arrowValue ρ' (φ.toEquiv s t p)

theorem sameMark_symm_iff {φ : ArcEquiv σ σ'} {ρ : PathTransport O G} {ρ' : PathTransport O' G} :
    φ.symm.SameMark ρ' ρ ↔ φ.SameMark ρ ρ' := by
  refine forall₂_congr fun s t => ((φ.toEquiv s t).forall_congr_right (q := fun p =>
    arrowValue ρ' p = arrowValue ρ ((φ.toEquiv s t).symm p))).symm.trans (forall_congr' fun p => ?_)
  rw [Equiv.symm_apply_apply, eq_comm]

theorem SameMark.comap_eq {φ : ArcEquiv σ σ'} {ρ : PathTransport O G} {ρ' : PathTransport O' G}
    (h : φ.SameMark ρ ρ') : ρ.comap σ = ρ'.comap σ' :=
  PathTransport.ext' fun β => by
    have := h _ _ (pathArrow (β.map σ.continuous))
    rwa [φ.map_boundary] at this

/-- Every bundle on the one part has the marks of a bundle on the other one. -/
theorem exists_sameMark (φ : ArcEquiv σ σ') (hσ : Injective σ) (hO : ∀ o, ∃ s, Joined (σ s) o)
    (ρ' : PathTransport O' G) : ∃ ρ : PathTransport O G, φ.SameMark ρ ρ' := by
  choose s hs using hO
  let α : ∀ o, FundamentalGroupoid.mk (σ (s o)) ⟶ .mk o := fun o => pathArrow (hs o).somePath
  let ρ : PathTransport O G :=
    { toFun := fun {a b} p =>
        arrowValue ρ' (φ.toEquiv (s a) (s b) (α a ≫ pathArrow p ≫ inv (α b)))
      map_trans := fun {a b c} p q => by
        rw [← arrowValue_comp, ← φ.map_comp]
        simp only [pathArrow_trans, Category.assoc, IsIso.inv_hom_id_assoc]
      map_homotopic := fun h => by rw [pathArrow_eq h] }
  let k : O → G := Function.extend σ (fun t => arrowValue ρ' (φ.toEquiv _ _ (α (σ t)))) 1
  have hk : ∀ t, k (σ t) = arrowValue ρ' (φ.toEquiv _ _ (α (σ t))) := fun t => hσ.extend_apply _ _ t
  refine ⟨ρ.gauge k, fun t u p => ?_⟩
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  change (k (σ t))⁻¹ * arrowValue ρ' _ * k (σ u) = _
  rw [hk, hk, mul_assoc, inv_mul_eq_iff_eq_mul, ← arrowValue_comp, ← arrowValue_comp, ← φ.map_comp,
    ← φ.map_comp]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end ArcEquiv

/-- Bundles with the same transport along all paths between points of the surface are isomorphic
over the surface. -/
theorem exists_gauge_of_arrowValue_eq {σ : C(S, O)} (hO : ∀ o, ∃ s, Joined (σ s) o)
    {ρ ρ' : PathTransport O G}
    (h : ∀ s t (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)), arrowValue ρ p = arrowValue ρ' p) :
    ∃ k : O → G, (∀ s, k (σ s) = 1) ∧ ρ.gauge k = ρ' := by
  choose s hs using hO
  let α : ∀ o, Path (σ (s o)) o := fun o => (hs o).somePath
  refine ⟨fun o => (ρ.toFun (α o))⁻¹ * ρ'.toFun (α o), fun t => ?_, PathTransport.ext' fun p => ?_⟩
  · rw [inv_mul_eq_one]
    exact h _ _ (pathArrow (α (σ t)))
  · rename_i a b
    have := h _ _ (pathArrow (((α a).trans p).trans (α b).symm))
    simp only [arrowValue_pathArrow, PathTransport.map_trans, PathTransport.toFun_symm,
      mul_inv_eq_iff_eq_mul] at this
    rw [PathTransport.gauge_toFun, mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
      ← mul_assoc (ρ.toFun p), ← mul_assoc (ρ.toFun (α a)), ← mul_assoc (ρ.toFun (α a)), this]
    group

/-- **Unions for flat bundles**: `C` is the union of `O` and `B` along `S`, and bundles on `O` and
`B` which agree on `S` are the restrictions of exactly one bundle on `C`. -/
structure IsFlatUnion (σ : C(S, O)) (τ : C(S, B)) (i : C(O, C)) (j : C(B, C)) : Prop where
  injective_left : Injective i
  injective_right : Injective j
  seam : i.comp σ = j.comp τ
  exists_seam : ∀ {o b}, i o = j b → ∃ s, σ s = o
  existsUnique : ∀ {G : Type} [Group G] (ρ : PathTransport O G) (ρ' : PathTransport B G),
    ρ.comap σ = ρ'.comap τ → ∃! θ : PathTransport C G, θ.comap i = ρ ∧ θ.comap j = ρ'

namespace IsFlatUnion

variable {σ : C(S, O)} {σ' : C(S, O')} {τ : C(S, B)} {i : C(O, C)} {j : C(B, C)} {i' : C(O', C')}
  {j' : C(B, C')} {G : Type} [Group G]

/-- Bundles on a union with the same restriction to `B` and the same transport along the paths in
`O` between points of the surface have the same holonomy at the points of `B`. -/
theorem holonomyHom_eq (h : IsFlatUnion σ τ i j) (hO : ∀ o, ∃ s, Joined (σ s) o)
    {ρ ρ' : PathTransport C G} (hB : ρ.comap j = ρ'.comap j)
    (hA : ∀ s t (p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t)),
      arrowValue (ρ.comap i) p = arrowValue (ρ'.comap i) p) (b : B) :
    ρ.holonomyHom (j b) = ρ'.holonomyHom (j b) := by
  obtain ⟨k, hk, hk'⟩ := exists_gauge_of_arrowValue_eq hO hA
  let K : C → G := Function.extend i k 1
  have hKi : ∀ o, K (i o) = k o := fun o => h.injective_left.extend_apply _ _ o
  have hKj : ∀ b, K (j b) = 1 := fun b => by
    by_cases hb : ∃ o, i o = j b
    · obtain ⟨o, ho⟩ := hb
      obtain ⟨s, rfl⟩ := h.exists_seam ho
      rw [← ho, hKi, hk]
    · exact Function.extend_apply' _ _ _ hb
  have e : ρ.gauge K = ρ' := by
    refine (h.existsUnique (ρ'.comap i) (ρ'.comap j) ?_).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [← PathTransport.comap_comp, ← PathTransport.comap_comp, h.seam]
    · rw [PathTransport.comap_gauge, ← hk']
      exact congrArg _ (funext hKi)
    · rw [PathTransport.comap_gauge, hB, show K ∘ j = fun _ => 1 from funext hKj,
        PathTransport.gauge_one]
  refine MonoidHom.ext fun c => ?_
  rw [← e, PathTransport.holonomyHom_gauge, hKj, inv_one, one_mul, mul_one]

/-- The homomorphism of the exchange. -/
theorem exists_exchangeHom (φ : ArcEquiv σ σ') (h : IsFlatUnion σ τ i j)
    (h' : IsFlatUnion σ' τ i' j') (hσ : Injective σ) (hO : ∀ o, ∃ s, Joined (σ s) o)
    [PathConnectedSpace C'] (b : B) :
    ∃ ξ : FundamentalGroup C (j b) →* FundamentalGroup C' (j' b),
      (∀ l, ξ (FundamentalGroup.map j b l) = FundamentalGroup.map j' b l) ∧
      (∃ θ : PathTransport C (FundamentalGroup C' (j' b)), θ.holonomyHom (j b) = ξ ∧
        ∃ θ' : PathTransport C' (FundamentalGroup C' (j' b)), θ'.holonomyHom (j' b) = .id _ ∧
          θ.comap j = θ'.comap j' ∧ φ.SameMark (θ.comap i) (θ'.comap i')) ∧
      ∀ {G : Type} [Group G] (ρ : PathTransport C G) (ρ' : PathTransport C' G),
        ρ.comap j = ρ'.comap j' → φ.SameMark (ρ.comap i) (ρ'.comap i') →
          ρ.holonomyHom (j b) = (ρ'.holonomyHom (j' b)).comp ξ := by
  obtain ⟨θ', hθ'⟩ := PathTransport.exists_holonomyHom_eq (j' b) (MonoidHom.id _)
  obtain ⟨μ, hμ⟩ := φ.exists_sameMark hσ hO (θ'.comap i')
  obtain ⟨θ, ⟨hθi, hθj⟩, -⟩ := h.existsUnique μ (θ'.comap j') (by
    rw [hμ.comap_eq, ← PathTransport.comap_comp, ← PathTransport.comap_comp, h'.seam])
  have hmark : φ.SameMark (θ.comap i) (θ'.comap i') := by rwa [hθi]
  refine ⟨θ.holonomyHom (j b), fun l => ?_, ⟨θ, rfl, θ', hθ', hθj, hmark⟩,
    fun {G} _ ρ ρ' hB hA => ?_⟩
  · have h1 : (θ.comap j).holonomyHom b l = (θ'.comap j').holonomyHom b l := by rw [hθj]
    refine Eq.trans ?_ (h1.trans (Eq.trans ?_
      (DFunLike.congr_fun hθ' (FundamentalGroup.map j' b l))))
    all_goals
      induction l using Quotient.inductionOn with
      | _ γ => rfl
  · let η := ρ'.holonomyHom (j' b)
    obtain ⟨k, hk1, hk⟩ := PathTransport.exists_eq_gauge_of_forall_loop (θ'.map η) ρ' (j' b)
      fun p => by
        have h1 := DFunLike.congr_fun hθ' (FundamentalGroup.fromPath (.mk p))
        rw [PathTransport.holonomyHom_mk] at h1
        refine (inv_injective (Eq.trans ?_ (ρ'.holonomyHom_mk p))).symm
        exact (map_inv η _).symm.trans (congrArg η h1)
    let K : C → G := Function.extend j (k ∘ j') 1
    have hK : ∀ c, K (j c) = k (j' c) := fun c => h.injective_right.extend_apply _ _ c
    rw [h.holonomyHom_eq hO (ρ := ρ) (ρ' := (θ.map η).gauge K) ?_ ?_ b]
    · refine MonoidHom.ext fun c => ?_
      rw [PathTransport.holonomyHom_gauge, hK, hk1, inv_one, one_mul, mul_one]
      induction c using Quotient.inductionOn with
      | _ γ => exact (map_inv η _).symm
    · rw [hB, hk, PathTransport.comap_gauge, PathTransport.comap_gauge,
        show K ∘ j = k ∘ j' from funext hK]
      exact congrArg (fun ν : PathTransport B _ => (ν.map η).gauge (k ∘ j')) hθj.symm
    · intro s t p
      have hs : ∀ s, K (i (σ s)) = k (i' (σ' s)) := fun s =>
        (congrArg K (DFunLike.congr_fun h.seam s)).trans
          ((hK _).trans (congrArg k (DFunLike.congr_fun h'.seam s).symm))
      have hp := hmark s t p
      rw [hA]
      generalize φ.toEquiv s t p = p' at hp ⊢
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      obtain ⟨p', rfl⟩ := Path.Homotopic.Quotient.mk_surjective p'
      rw [hk]
      change (k (i' (σ' s)))⁻¹ * η (arrowValue (θ'.comap i') (pathArrow p')) * k (i' (σ' t)) =
        (K (i (σ s)))⁻¹ * η (arrowValue (θ.comap i) (pathArrow p)) * K (i (σ t))
      rw [hs, hs]
      exact congrArg (fun g => (k (i' (σ' s)))⁻¹ * η g * k (i' (σ' t))) hp.symm

/-- **Exchange of a part.**  Let `C` be the union of `O` and `B`, and `C'` that of `O'` and `B`,
where `O` and `O'` look the same from the surface.  Then `C` and `C'` have the same fundamental
group over that of `B`, and flat bundles which agree on `B` and have the same marks on `O` and `O'`
have the same holonomy. -/
theorem exists_exchange (φ : ArcEquiv σ σ') (h : IsFlatUnion σ τ i j) (h' : IsFlatUnion σ' τ i' j')
    (hσ : Injective σ) (hσ' : Injective σ') (hO : ∀ o, ∃ s, Joined (σ s) o)
    (hO' : ∀ o, ∃ s, Joined (σ' s) o) [PathConnectedSpace C] [PathConnectedSpace C'] (b : B) :
    ∃ ξ : FundamentalGroup C (j b) ≃* FundamentalGroup C' (j' b),
      (∀ l, ξ (FundamentalGroup.map j b l) = FundamentalGroup.map j' b l) ∧
      ∀ {G : Type} [Group G] (ρ : PathTransport C G) (ρ' : PathTransport C' G),
        ρ.comap j = ρ'.comap j' → φ.SameMark (ρ.comap i) (ρ'.comap i') →
          ∀ c, ρ.holonomyHom (j b) c = ρ'.holonomyHom (j' b) (ξ c) := by
  obtain ⟨ξ, hξ, ⟨θ, hθ, θ', hθ', hj, hm⟩, H⟩ := exists_exchangeHom φ h h' hσ hO b
  obtain ⟨ξ', -, ⟨μ, hμ, μ', hμ', hj', hm'⟩, H'⟩ := exists_exchangeHom φ.symm h' h hσ' hO' b
  refine ⟨MonoidHom.toMulEquiv ξ ξ' ?_ ?_, hξ,
    fun ρ ρ' h1 h2 c => DFunLike.congr_fun (H ρ ρ' h1 h2) c⟩
  · rw [← hμ', ← hμ]
    exact (H μ' μ hj'.symm (ArcEquiv.sameMark_symm_iff.1 hm')).symm
  · rw [← hθ', ← hθ]
    exact (H' θ' θ hj.symm (ArcEquiv.sameMark_symm_iff.2 hm)).symm

end IsFlatUnion

end UniversalPairing
