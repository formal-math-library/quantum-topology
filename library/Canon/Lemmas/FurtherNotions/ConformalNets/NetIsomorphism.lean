/-
Conformal nets along isomorphisms.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Conformal nets along isomorphisms

The axioms of a conformal net hold for a net when they hold for an isomorphic one. The spaces on
which the algebras act do not matter: an isomorphism of von Neumann algebras is normal.

## Main definitions

* `FurtherNotions.ConformalNets.replaceAlg`: a net with its algebras replaced by isomorphic ones.

## Main results

* `FurtherNotions.ConformalNets.satisfiesAxioms_of_bijective`: the axioms along an isomorphism.
* `FurtherNotions.ConformalNets.exists_isConformal_iff`: a net is isomorphic to a conformal one exactly
  when it satisfies the axioms and its algebras have separable preduals.
-/

open Filter Topology VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- A normal homomorphism carries uniform convergence of coefficients on the unit ball to uniform
convergence. -/
theorem eventually_inner_of_hom {M N P : VonNeumannAlgCat.{0}} (σ : NormalStarAlgHom M.alg N.alg)
    {F : ℕ → P.Elements → M.Elements} {G : P.Elements → M.Elements} {r : ℝ}
    (hF : ∀ n x, ‖x.1‖ ≤ 1 → ‖(F n x - G x).1‖ ≤ r)
    (h : ∀ ξ η : M.space, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : P.Elements, ‖x.1‖ ≤ 1 →
      ‖⟪ξ, (F n x).1 η⟫_ℂ - ⟪ξ, (G x).1 η⟫_ℂ‖ ≤ ε)
    (ξ η : N.space) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : P.Elements, ‖x.1‖ ≤ 1 →
      ‖⟪ξ, (σ (F n x)).1 η⟫_ℂ - ⟪ξ, (σ (G x)).1 η⟫_ℂ‖ ≤ ε := by
  let d : ℕ × {x : P.Elements // ‖x.1‖ ≤ 1} → M.Elements := fun p => F p.1 p.2.1 - G p.2.1
  have hlim : Tendsto (fun p => toWOT (d p)) ((atTop : Filter ℕ) ×ˢ ⊤)
      (𝓝 (toWOT (0 : M.Elements))) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro a b
    show Tendsto (fun p => ⟪b, (d p).1 a⟫_ℂ) _ (𝓝 ⟪b, (0 : M.space →L[ℂ] M.space) a⟫_ℂ)
    rw [zero_apply, inner_zero_right, Metric.tendsto_nhds]
    intro δ hδ
    refine ((h b a (δ / 2) (half_pos hδ)).prod_inl ⊤).mono fun p hp => ?_
    rw [dist_zero_right]
    have := hp p.2.1 p.2.2
    rw [← inner_sub_right] at this
    exact this.trans_lt (half_lt_self hδ)
  have key := IsNormalMap.tendsto σ.rep σ.isNormal
    (Eventually.of_forall fun p => hF p.1 p.2.1 p.2.2 :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ ⊤, ‖(d p).1‖ ≤ r) hlim η ξ
  rw [Metric.tendsto_nhds] at key
  filter_upwards [(key ε hε).curry] with n hn x hx
  have h' := eventually_top.1 hn ⟨x, hx⟩
  rw [map_zero, zero_apply, inner_zero_right, dist_zero_right, map_sub,
    sub_apply, inner_sub_right] at h'
  exact h'.le

/-- **The axioms of a conformal net hold along an isomorphism.** -/
theorem satisfiesAxioms_of_bijective (hA : A.SatisfiesAxioms)
    (π : ∀ I, (B.alg I).Elements →⋆ₐ[ℂ] (A.alg I).Elements) (hb : ∀ I, Function.Bijective (π I))
    (hπ : ∀ {I J : Interval} (f : Interval.Emb I J) x, π J (B.map f x) = A.map f (π I x)) :
    B.SatisfiesAxioms := by
  let e : ∀ I, NormalStarAlgHom (B.alg I).alg (A.alg I).alg := fun I =>
    ⟨π I, isNormalMap_of_bijective (π I) (hb I)⟩
  choose σ h₁ h₂ using fun I => (e I).exists_inverse (hb I)
  have hσ : ∀ I x, σ I (e I x) = x := fun I x => congrArg (fun f => f x) (h₁ I)
  have hσ' : ∀ I y, e I (σ I y) = y := fun I y => congrArg (fun f => f y) (h₂ I)
  have hB : ∀ {I J : Interval} (f : Interval.Emb I J) x, B.map f x = σ J (A.map f (e I x)) :=
    fun f x => (hσ _ _).symm.trans (congrArg (σ _) (hπ f x))
  have hj : ∀ {I J : Interval} (f : Interval.Emb I J) y, σ J (A.map f y) = B.map f (σ I y) :=
    fun f y => ((hB f _).trans (by rw [hσ'])).symm
  have hdouble : ∀ {I J D : Interval} (j : Interval.Emb J I) (s t : Interval.Emb J D),
      A.ExtendsToDouble (A.alg I) (A.map j) s t → B.ExtendsToDouble (B.alg I) (B.map j) s t := by
    rintro I J D j s t ⟨S, Φ, hΦ, hs, ht⟩
    refine ⟨S.pullback (e I) (hb I), Φ.comp (π D), hΦ.comp (e D), fun x => ?_, fun x => ?_⟩
    · exact (congrArg Φ (hπ s x)).trans ((hs _).trans (congrArg S.rep (hπ j x).symm))
    · exact (congrArg Φ (hπ t x)).trans ((ht _).trans
        (congrArg (fun y => (S.right y).unop) (hπ j x).symm))
  exact
    { continuous := fun {I J} f g hfg ξ η ε hε => by
        have h := eventually_inner_of_hom (σ J) (F := fun n y => A.map (f n) y)
          (G := fun y => A.map g y) (r := 2) (fun n y hy => ?_) (hA.continuous f g hfg) ξ η hε
        · filter_upwards [h] with n hn x hx
          rw [hB, hB]
          exact hn (e I x) (((e I).isNormal.1 x).trans hx)
        · exact (norm_sub_le _ _).trans ((add_le_add (((A.map_normal _).1 y).trans hy)
            (((A.map_normal _).1 y).trans hy)).trans_eq one_add_one_eq_two)
      locality := fun {I J K} f g hd x y => (hb K).1 <| by
        rw [map_mul, map_mul, hπ, hπ]
        exact hA.locality f g hd _ _
      strongAdditivity := fun {I J K} f g hc => by
        refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => Subtype.prop _)
          (Set.range_subset_iff.2 fun x => Subtype.prop _), fun Q hQ z hz => ?_⟩
        have h := IsNormalMap.apply_mem_of_generators
          ((hA.strongAdditivity f g hc).2 (subset_generated _)) (σ K).rep (σ K).isNormal Q ?_
          (e K ⟨z, hz⟩)
        · have h' : (σ K (e K ⟨z, hz⟩)).1 ∈ Q := h
          rwa [hσ] at h'
        · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
          · exact ⟨A.map f x, rfl, hQ (Or.inl ⟨σ I x, congrArg Subtype.val (hj f x).symm⟩)⟩
          · exact ⟨A.map g x, rfl, hQ (Or.inr ⟨σ J x, congrArg Subtype.val (hj g x).symm⟩)⟩
      split := fun {I J K} f g hf hg hd => by
        obtain ⟨Φ, hl, hr⟩ := hA.split f g hf hg hd
        obtain ⟨t, htl, htr⟩ := NormalStarAlgHom.exists_tensor (e I) (e J)
        refine ⟨(σ K).comp (Φ.comp t), fun x => ?_, fun y => ?_⟩
        · show σ K (Φ (t (leftFactor _ x))) = _
          rw [htl, hl, hB]
        · show σ K (Φ (t (rightFactor _ y))) = _
          rw [htr, hr, hB]
      innerCovariance := fun {I} f hf hfix => by
        obtain ⟨u, hu, h⟩ := hA.innerCovariance f hf hfix
        refine ⟨σ I u, Unitary.map_mem (σ I).toStarAlgHom hu, fun x => (hb I).1 ?_⟩
        rw [hπ, h, map_mul, map_mul, map_star]
        exact (congrArg (fun v => v * π I x * star v) (hσ' I u)).symm
      vacuumSectorLo := fun I _ h h' => hdouble _ _ _ (hA.vacuumSectorLo I h h')
      vacuumSectorHi := fun I _ h h' => hdouble _ _ _ (hA.vacuumSectorHi I h h') }

/-- The net whose algebras are replaced by isomorphic ones. -/
def replaceAlg (A : Net) (M : Interval → VonNeumannAlgCat.{0})
    (e : ∀ I, (A.alg I).Elements ≃⋆ₐ[ℂ] (M I).Elements) : Net where
  alg := M
  map {I J} f := (e J).toAlgEquiv.toLinearMap ∘ₗ A.map f ∘ₗ (e I).symm.toAlgEquiv.toLinearMap
  map_one {I J} f := by
    show e J (A.map f ((e I).symm 1)) = 1
    rw [map_one, A.map_one, map_one]
  map_star {I J} f x := by
    show e J (A.map f ((e I).symm (star x))) = star (e J (A.map f ((e I).symm x)))
    rw [map_star, A.map_star, map_star]
  map_mul {I J} f hf x y := by
    show e J (A.map f ((e I).symm (x * y))) = _
    rw [map_mul, A.map_mul f hf, map_mul]
    rfl
  map_mul_rev {I J} f hf x y := by
    show e J (A.map f ((e I).symm (x * y))) = _
    rw [map_mul, A.map_mul_rev f hf, map_mul]
    rfl
  map_normal {I J} f := ((NormalStarAlgHom.ofEquiv (e J)).isNormal.comp_map
    (A.map_normal f)).comp (NormalStarAlgHom.ofEquiv (e I).symm)
  map_injective {I J} f x y h := (e I).symm.injective (A.map_injective f ((e J).injective h))
  map_id I x := by
    show e I (A.map _ ((e I).symm x)) = x
    rw [A.map_id, StarAlgEquiv.apply_symm_apply]
  map_comp {I J K} g f x := by
    show e K (A.map _ ((e I).symm x)) = e K (A.map g ((e J).symm (e J (A.map f ((e I).symm x)))))
    rw [A.map_comp, StarAlgEquiv.symm_apply_apply]

/-- **The nets isomorphic to a conformal net** are those that satisfy the axioms and whose algebras
have separable preduals, that is, are isomorphic to algebras of operators on separable spaces. -/
theorem exists_isConformal_iff : (∃ B : Net, B.IsConformal ∧ B.IsDirectSum fun _ : Fin 1 => A) ↔
    A.SatisfiesAxioms ∧ ∀ I, ∃ M : VonNeumannAlgCat.{0}, TopologicalSpace.SeparableSpace M.space ∧
      Nonempty ((A.alg I).Elements ≃⋆ₐ[ℂ] M.Elements) := by
  constructor
  · rintro ⟨B, hB, π, hπ, hb⟩
    have hb' : ∀ I, Function.Bijective (π 0 I) := fun I =>
      ⟨fun x y h => (hb I).1 (funext fun i => Subsingleton.elim 0 i ▸ h),
        fun y => ((hb I).2 fun _ => y).imp fun x hx => congrFun hx 0⟩
    let e := fun I => StarAlgEquiv.ofBijective (π 0 I) (hb' I)
    refine ⟨satisfiesAxioms_of_bijective hB.toSatisfiesAxioms (fun I => (e I).symm.toStarAlgHom)
      (fun I => (e I).symm.bijective) fun {I J} f x => ?_, fun I => ⟨B.alg I, hB.separable I,
        ⟨(e I).symm⟩⟩⟩
    show (e J).symm (A.map f x) = B.map f ((e I).symm x)
    rw [StarAlgEquiv.symm_apply_eq]
    exact ((hπ 0 f _).trans (congrArg (A.map f) ((e I).apply_symm_apply x))).symm
  · rintro ⟨hA, h⟩
    choose M hM e using h
    let σ := fun I => (e I).some
    have hσ : ∀ {I J : Interval} (f : Interval.Emb I J) x,
        (σ J).symm ((replaceAlg A M σ).map f x) = A.map f ((σ I).symm x) := fun f x =>
      (σ _).symm_apply_apply _
    refine ⟨replaceAlg A M σ, ⟨satisfiesAxioms_of_bijective hA (fun I => (σ I).symm.toStarAlgHom)
      (fun I => (σ I).symm.bijective) hσ, hM⟩, fun _ I => (σ I).symm.toStarAlgHom,
      fun _ _ _ f x => hσ f x, fun I => ⟨fun x y h => (σ I).symm.injective (congrFun h 0),
        fun y => ⟨σ I (y 0), funext fun i => ?_⟩⟩⟩
    obtain rfl := Subsingleton.elim 0 i
    exact (σ I).symm_apply_apply _

end FurtherNotions.ConformalNets
