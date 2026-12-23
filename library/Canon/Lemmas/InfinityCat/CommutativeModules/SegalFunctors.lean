import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommutativeModules.FamiliesOver
import Canon.Lemmas.InfinityCat.CommutativeModules.Over

/-!
# The functors between fibres of modules over inert maps

Over an inert map `f` out of `{*, 1, …, n}` the functor between fibres of modules over one
algebra is precomposition with `f` on families: the homotopy to it is given by collapsing the
semi-inert maps over the step `f`, and its components are coCartesian (Lurie, *Higher algebra*,
Proposition 3.3.3.18).

## Main results

* `InfinityCat.commutativeModulesOver.exists_fibreLift`
* `InfinityCat.commutativeModulesOver.exists_isAssociatedFunctor_of_isInert`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SemiInertFrom

variable {n m : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m}

/-- The semi-inert maps at the start of the step, as semi-inert maps. -/
theorem inclStart_toArrows :
    inclStart (f := f) ⋙ SemiInertOver.toArrows (ComposableArrows.mk₁ f) =
      SemiInertOver.toArrows (ComposableArrows.mk₀ (FinPtd.of.{u} n)) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (ObjectProperty.hom_ext _
    (Arrow.hom_ext _ _ ((ComposableArrows.mk₁ f).map_id 0) rfl))

/-- The semi-inert maps at the end of the step, as semi-inert maps. -/
theorem inclEnd_toArrows :
    inclEnd (f := f) ⋙ SemiInertOver.toArrows (ComposableArrows.mk₁ f) =
      SemiInertOver.toArrows (ComposableArrows.mk₀ (FinPtd.of.{u} m)) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (ObjectProperty.hom_ext _
    (Arrow.hom_ext _ _ ((ComposableArrows.mk₁ f).map_id 1) rfl))

/-- A chain over the step at one end, among the pairs over it. -/
theorem ofDomain_eq_of_arrows {d : SimplexCategoryᵒᵖ} {k : ℕ}
    (F : SemiInertFrom.{u} k ⥤ SemiInertOver (ComposableArrows.mk₁ f))
    (hF : F ⋙ SemiInertOver.toArrows (ComposableArrows.mk₁ f) =
      SemiInertOver.toArrows (ComposableArrows.mk₀ (FinPtd.of.{u} k))) (t : Fin 2)
    (ht : ∀ a, SemiInertOver.lev (F.obj a) = t) (z : (nerve (SemiInertFrom.{u} k)).obj d)
    (r : (matchedPairs (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) : Δ[1] ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj d)
    (h₁ : ∀ i, stdSimplex.asOrderHom r.1.1 i = t)
    (h₂ : r.1.2 = (nerveMap (SemiInertOver.toArrows _)).app d z) :
    (SemiInertOver.ofDomain _).app d r = (nerveMap F).app d z := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (SemiInertOver.toDomain_ofDomain (ComposableArrows.mk₁ f)) d) ((nerveMap F).app d z)
  refine (congrArg ((SemiInertOver.ofDomain _).app d) (Subtype.ext (Prod.ext
    (stdSimplex.ext _ _ fun i ↦ ?_) ?_))).trans e
  · exact (h₁ i).trans (ht _).symm
  · exact h₂.trans (congrArg
      (fun G ↦ (z : ComposableArrows (SemiInertFrom.{u} k) d.unop.len) ⋙ G) hF.symm)

section Step

variable (K : SSet.{u})

/-- The step as a simplex of pointed sets. -/
noncomputable abbrev stepChain (f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m) :
    (Δ[1] : SSet.{u}) ⟶ NFin.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)

/-- The semi-inert maps over the step with parameters. -/
noncomputable abbrev stepPairs (f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m) :
    (((K ⊗ Δ[1]) ⊗ semiInertArrows.{u}) : SSet.{u}).Subcomplex :=
  matchedPairs (snd K Δ[1] ≫ stepChain f) semiInertArrows.source

/-- Forgetting the parameters. -/
noncomputable def toStep (f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m) : (stepPairs K f : SSet.{u}) ⟶
    (matchedPairs (stepChain f) semiInertArrows.source : SSet.{u}) :=
  matchedPairs.map (snd K Δ[1]) (stepChain f) semiInertArrows.source

/-- The pairs over the step with parameters, collapsed to semi-inert maps out of the start. -/
noncomputable def stepCollapse (hf : FinPtd.IsInert f) :
    (stepPairs K f : SSet.{u}) ⟶ nerve (SemiInertFrom.{u} n) :=
  toStep K f ≫ SemiInertOver.ofDomain (ComposableArrows.mk₁ f) ≫ nerveMap (collapse hf)

variable {K} (hf : FinPtd.IsInert f) {d : SimplexCategoryᵒᵖ} (p : (stepPairs K f : SSet.{u}).obj d)

/-- The semi-inert maps of a pair over the step. -/
theorem arrows_ofDomain_step :
    (nerveMap (SemiInertOver.toArrows (ComposableArrows.mk₁ f))).app d
      ((SemiInertOver.ofDomain (ComposableArrows.mk₁ f)).app d ((toStep K f).app d p)) = p.1.2 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SemiInertOver.ofDomain_toArrows (ComposableArrows.mk₁ f)) d) ((toStep K f).app d p) :).trans rfl

/-- The collapse keeps the targets. -/
theorem stepCollapse_target :
    (SemiInertOver.target _).app d ((stepCollapse K hf).app d p) =
      semiInertArrows.target.app d p.1.2 :=
  (congrArg (semiInertArrows.target.app d) (arrows_ofDomain_step p) :)

/-- The collapse keeps null maps null. -/
theorem stepCollapse_null (hp : p.1.2 ∈ semiInertArrows.null.obj d) :
    (stepCollapse K hf).app d p ∈
      (semiInertArrows.null.preimage (nerveMap (SemiInertOver.toArrows _))).obj d := fun i ↦
  FinPtd.IsNull.comp_left
    ((congrArg (· ∈ semiInertArrows.null.obj d) (arrows_ofDomain_step p)).mpr hp i)

/-- At the start the collapse changes nothing. -/
theorem stepCollapse_start (z : (nerve (SemiInertFrom.{u} n)).obj d)
    (h₁ : ∀ i, stdSimplex.asOrderHom p.1.1.2 i = 0)
    (h₂ : p.1.2 = (nerveMap (SemiInertOver.toArrows _)).app d z) :
    (stepCollapse K hf).app d p = z := by
  refine (congrArg ((nerveMap (collapse hf)).app d)
    (ofDomain_eq_of_arrows inclStart inclStart_toArrows 0 (fun _ ↦ rfl) z ((toStep K f).app d p)
      h₁ h₂)).trans ?_
  exact congrArg (fun G ↦ (z : ComposableArrows (SemiInertFrom.{u} n) d.unop.len) ⋙ G)
    (inclStart_collapse hf)

/-- At the end the collapse is precomposition. -/
theorem stepCollapse_end (z : (nerve (SemiInertFrom.{u} m)).obj d)
    (h₁ : ∀ i, stdSimplex.asOrderHom p.1.1.2 i = 1)
    (h₂ : p.1.2 = (nerveMap (SemiInertOver.toArrows _)).app d z) :
    (stepCollapse K hf).app d p = (nerveMap (precomp hf)).app d z :=
  (congrArg ((nerveMap (collapse hf)).app d)
    (ofDomain_eq_of_arrows inclEnd inclEnd_toArrows 1 (fun _ ↦ rfl) z ((toStep K f).app d p)
      h₁ h₂) :)

end Step

end SemiInertFrom

namespace commutativeModulesOver

open SemiInertFrom commutativeModules

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})
  (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The modules over `A` at `{*, 1, …, n}`. -/
noncomputable abbrev fibreAt (n : ℕ) : SSet.{u} :=
  fibre (commutativeModulesOver.proj q A) (NFin.pt.{u} n)

/-- Their inclusion into all modules. -/
noncomputable abbrev fibreIncl (n : ℕ) : fibreAt q A n ⟶ commutativeModules q :=
  (fibre (commutativeModulesOver.proj q A) (NFin.pt.{u} n)).ι ≫ (commutativeModulesOver q A).ι

/-- The pointed set of the modules in a fibre. -/
theorem fibreIncl_toFinPointed (n : ℕ) :
    fibreIncl q A n ≫ toFinPointed q = SSet.const (NFin.pt.{u} n) := by
  rw [Category.assoc]
  exact fibre_ι_comp (commutativeModulesOver.proj q A) _

/-- The algebra of the modules in a fibre. -/
theorem fibreIncl_toAlgebras (n : ℕ) : fibreIncl q A n ≫ toAlgebras q = SSet.const A := by
  rw [Category.assoc, fibre_ι_comp, comp_const]

variable {q A}

/-- A map to modules over a constant set and algebra lands in the fibre. -/
theorem exists_fibreLift {K : SSet.{u}} {n : ℕ} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hA : φ ≫ toAlgebras q = SSet.const A) : ∃ ψ : K ⟶ fibreAt q A n, ψ ≫ fibreIncl q A n = φ := by
  let ψ₀ : K ⟶ commutativeModulesOver q A := Subcomplex.lift φ (range_le_fibre _ _ _ hA)
  have h₀ : ψ₀ ≫ commutativeModulesOver.proj q A = SSet.const (NFin.pt.{u} n) := by
    rw [commutativeModulesOver.proj, ← Category.assoc, Subcomplex.lift_ι, hφ]
  exact ⟨Subcomplex.lift ψ₀ (range_le_fibre _ _ _ h₀),
    by rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]⟩

/-- A family on the semi-inert maps out of the start extends over the step, by collapsing. -/
theorem exists_stepMap [InnerFibration q] {n m : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m}
    (hf : FinPtd.IsInert f) {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hA : φ ≫ toAlgebras q = SSet.const A) :
    ∃ h : K ⊗ Δ[1] ⟶ commutativeModules q, h ≫ toFinPointed q = snd K Δ[1] ≫ stepChain f ∧
      h ≫ toAlgebras q = SSet.const A ∧
      ∀ d (p : (stepPairs K f : SSet.{u}).obj d)
        (hx : (toFinPointed q).app d (h.app d p.1.1) = semiInertArrows.source.app d p.1.2),
        value (h.app d p.1.1) p.1.2 hx =
          (familyOf φ hφ).app d ((stepCollapse K hf).app d p, p.1.1.1) := by
  let U := familyOf φ hφ
  let D := stepPairs K f
  let H : (D : SSet.{u}) ⟶ C := lift (stepCollapse K hf) (D.ι ≫ fst _ _ ≫ fst _ _) ≫ U
  have hU : ∀ d (z : (nerve (SemiInertFrom.{u} n)).obj d) (k : K.obj d),
      q.app d (U.app d (z, k)) = (SemiInertOver.target _).app d z := fun d z k ↦
    congrArg (fun ψ : nerve (SemiInertFrom.{u} n) ⊗ K ⟶ NFin.{u} ↦ ψ.app d (z, k))
      (familyOf_comp φ hφ)
  have hHapp : ∀ d (p : (D : SSet.{u}).obj d),
      H.app d p = U.app d ((stepCollapse K hf).app d p, p.1.1.1) := fun _ _ ↦ rfl
  have hH : H ≫ q = D.ι ≫ snd _ _ ≫ semiInertArrows.target := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    change q.app d (H.app d p) = semiInertArrows.target.app d p.1.2
    rw [hHapp, hU, stepCollapse_target hf p]
  have hnull : ∀ d (p : (D : SSet.{u}).obj d), p.1.2 ∈ semiInertArrows.null.obj d →
      H.app d p = (algebraEval q).app d
        ((SSet.const A : K ⊗ Δ[1] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).app d p.1.1,
          semiInertArrows.target.app d p.1.2) := fun d p hp ↦ by
    rw [algebraEval_const, hHapp, ← stepCollapse_target hf p]
    exact familyOf_null A φ hφ hA _ _ (stepCollapse_null hf p hp)
  have hinert : ∀ (t : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (p : (D : SSet.{u}) _⦋1⦌),
      p.1.1 = (K ⊗ Δ[1] : SSet.{u}).σ 0 t →
        NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
          IsCoCartesianEdge q (H.app _ p) := fun t p ht hp ↦ by
    rw [← stepCollapse_target hf p] at hp
    obtain ⟨a, b, g, hg⟩ := ComposableArrows.mk₁_surjective ((stepCollapse K hf).app _ p)
    rw [hg] at hp
    have hkey := (isModuleFamily_familyOf A φ hφ hA t.1).1.2 a b g
      (Subsingleton.elim (α := Fin 1) _ _) hp
    have e : ((stepCollapse K hf).app _ p, p.1.1.1) = (lift (𝟙 _) (SSet.const t.1) :
        nerve (SemiInertFrom.{u} n) ⟶ nerve (SemiInertFrom.{u} n) ⊗ K).app _
          (nerve.edgeMk g).edge := by
      refine Prod.ext hg ((congrArg Prod.fst ht).trans ?_)
      exact congrArg (fun r ↦ K.map (Quiver.Hom.op r) t.1)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    exact (congrArg (fun z ↦ IsCoCartesianEdge q (U.app _ z)) e).mpr hkey
  obtain ⟨h, hc, ha, hv⟩ := exists_ofPairs (snd K Δ[1] ≫ stepChain f)
    (SSet.const A : K ⊗ Δ[1] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) H hH hnull hinert
  exact ⟨h, hc, ha, fun d p hx ↦ (hv d p.1.1 p.1.2 hx p.2).trans (hHapp d p)⟩

/-- The start of the extension over the step. -/
theorem stepMap_start {n m : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m} (hf : FinPtd.IsInert f)
    {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hA : φ ≫ toAlgebras q = SSet.const A) (h : K ⊗ Δ[1] ⟶ commutativeModules q)
    (hc : h ≫ toFinPointed q = snd K Δ[1] ≫ stepChain f)
    (ha : h ≫ toAlgebras q = SSet.const A)
    (hv : ∀ d (p : (stepPairs K f : SSet.{u}).obj d) hx, value (h.app d p.1.1) p.1.2 hx =
      (familyOf φ hφ).app d ((stepCollapse K hf).app d p, p.1.1.1)) :
    ι₀ ≫ h = φ := by
  have hc₀ : (ι₀ ≫ h) ≫ toFinPointed q = SSet.const (NFin.pt.{u} n) := by
    rw [Category.assoc, hc]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
      heq_of_eq ((ComposableArrows.mk₁ f).map_id 0)
  have hA₀ : (ι₀ ≫ h) ≫ toAlgebras q = φ ≫ toAlgebras q := by
    rw [Category.assoc, ha, comp_const, hA]
  refine hom_ext_family hc₀ hφ hA₀ (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun zk ↦ ?_)
  obtain ⟨z, k⟩ := zk
  let k₀ : (K ⊗ Δ[1] : SSet.{u}).obj d := (ι₀ : K ⟶ K ⊗ Δ[1]).app d k
  have hx : (toFinPointed q).app d (h.app d k₀) =
      semiInertArrows.source.app d ((arrows n).app d z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) k).trans ((toPairs n K).app d (z, k)).2
  have hp : (snd K Δ[1] ≫ stepChain f).app d k₀ =
      semiInertArrows.source.app d ((arrows n).app d z) :=
    (congrArg (fun ψ : K ⊗ Δ[1] ⟶ NFin.{u} ↦ ψ.app d k₀) hc).symm.trans hx
  rw [familyOf_app (ι₀ ≫ h) hc₀ z k hx]
  refine (hv d ⟨(k₀, (arrows n).app d z), hp⟩ hx).trans ?_
  rw [stepCollapse_start hf ⟨(k₀, (arrows n).app d z), hp⟩ z (fun _ ↦ rfl) rfl]
  rfl

/-- The family at the end of the extension over the step. -/
theorem stepMap_end {n m : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m} (hf : FinPtd.IsInert f)
    {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (h : K ⊗ Δ[1] ⟶ commutativeModules q)
    (hc : h ≫ toFinPointed q = snd K Δ[1] ≫ stepChain f)
    (hv : ∀ d (p : (stepPairs K f : SSet.{u}).obj d) hx, value (h.app d p.1.1) p.1.2 hx =
      (familyOf φ hφ).app d ((stepCollapse K hf).app d p, p.1.1.1)) :
    ∃ hc₁ : (ι₁ ≫ h) ≫ toFinPointed q = SSet.const (NFin.pt.{u} m),
      familyOf (ι₁ ≫ h) hc₁ = nerveMap (precomp hf) ▷ K ≫ familyOf φ hφ := by
  have hc₁ : (ι₁ ≫ h) ≫ toFinPointed q = SSet.const (NFin.pt.{u} m) := by
    rw [Category.assoc, hc]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
      heq_of_eq ((ComposableArrows.mk₁ f).map_id 1)
  refine ⟨hc₁, SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun zk ↦ ?_⟩
  obtain ⟨z, k⟩ := zk
  let k₁ : (K ⊗ Δ[1] : SSet.{u}).obj d := (ι₁ : K ⟶ K ⊗ Δ[1]).app d k
  have hx : (toFinPointed q).app d (h.app d k₁) =
      semiInertArrows.source.app d ((arrows m).app d z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ d) k).trans ((toPairs m K).app d (z, k)).2
  have hp : (snd K Δ[1] ≫ stepChain f).app d k₁ =
      semiInertArrows.source.app d ((arrows m).app d z) :=
    (congrArg (fun ψ : K ⊗ Δ[1] ⟶ NFin.{u} ↦ ψ.app d k₁) hc).symm.trans hx
  rw [familyOf_app (ι₁ ≫ h) hc₁ z k hx]
  refine (hv d ⟨(k₁, (arrows m).app d z), hp⟩ hx).trans ?_
  rw [stepCollapse_end hf ⟨(k₁, (arrows m).app d z), hp⟩ z (fun _ ↦ rfl) rfl]
  rfl

/-- The components of the extension over the step are coCartesian. -/
theorem stepMap_component [InnerFibration q] {n m : ℕ}
    {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m} (hf : FinPtd.IsInert f)
    {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (h : K ⊗ Δ[1] ⟶ commutativeModules q)
    (hc : h ≫ toFinPointed q = snd K Δ[1] ≫ stepChain f)
    (hv : ∀ d (p : (stepPairs K f : SSet.{u}).obj d) hx, value (h.app d p.1.1) p.1.2 hx =
      (familyOf φ hφ).app d ((stepCollapse K hf).app d p, p.1.1.1)) (k : K _⦋0⦌) :
    IsCoCartesianEdge (commutativeModules.proj q)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := by
  let kt : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))
  rw [SSet.yonedaEquiv_comp]
  refine isCoCartesianEdge_proj_of_inert _ ?_ fun s hs ⟨T, hT⟩ ↦ ?_
  · have e : (toFinPointed q).app _ (h.app _ kt) = ComposableArrows.mk₁ f :=
      (congrArg (fun ψ : K ⊗ Δ[1] ⟶ NFin.{u} ↦ ψ.app _ kt) hc).trans
        ((SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1])) _).symm.trans (by
          rw [lift_snd_assoc, Category.id_comp]
          exact SSet.yonedaEquiv.apply_symm_apply _))
    rw [e]
    exact hf
  · have hp : (snd K Δ[1] ≫ stepChain f).app _ kt = semiInertArrows.source.app _ s :=
      (congrArg (fun ψ : K ⊗ Δ[1] ⟶ NFin.{u} ↦ ψ.app _ kt) hc).symm.trans hs
    rw [hv _ ⟨(kt, s), hp⟩ hs]
    have hz := eq_σ_of_target ((stepCollapse K hf).app _ ⟨(kt, s), hp⟩)
      ((stepCollapse_target hf ⟨(kt, s), hp⟩).trans hT)
    have hk : kt.1 = K.σ 0 k :=
      congrArg (fun r ↦ K.map (Quiver.Hom.op r) k) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    let w : (nerve (SemiInertFrom.{u} n) ⊗ K : SSet.{u}) _⦋0⦌ :=
      ((nerve (SemiInertFrom.{u} n)).δ 1 ((stepCollapse K hf).app _ ⟨(kt, s), hp⟩), k)
    have e : (familyOf φ hφ).app _ ((stepCollapse K hf).app _ ⟨(kt, s), hp⟩, kt.1) =
        C.σ 0 ((familyOf φ hφ).app _ w) :=
      (congrArg ((familyOf φ hφ).app _) (Prod.ext hz hk :
        ((stepCollapse K hf).app _ ⟨(kt, s), hp⟩, kt.1) =
          (nerve (SemiInertFrom.{u} n) ⊗ K : SSet.{u}).σ 0 w)).trans
        (SSet.σ_naturality_apply (familyOf φ hφ) 0 w)
    rw [e]
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
    exact isCoCartesianEdge_σ (inferInstance : InnerFibration q) _

/-- **The functor over an inert map is precomposition.** -/
theorem exists_isAssociatedFunctor_of_isInert [InnerFibration q] {n m : ℕ}
    {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m} (hf : FinPtd.IsInert f) :
    ∃ F : fibreAt q A n ⟶ fibreAt q A m,
      IsAssociatedFunctor (commutativeModulesOver.proj q A)
          (show Edge (NFin.pt.{u} n) (NFin.pt m) from nerve.edgeMk f) F ∧
        ∀ h, familyOf (F ≫ fibreIncl q A m) h =
          nerveMap (precomp hf) ▷ _ ≫
            familyOf (fibreIncl q A n) (fibreIncl_toFinPointed q A n) := by
  obtain ⟨h, hc, ha, hv⟩ := exists_stepMap hf (fibreIncl q A n) (fibreIncl_toFinPointed q A n)
    (fibreIncl_toAlgebras q A n)
  obtain ⟨hc₁, hfam⟩ := stepMap_end hf _ (fibreIncl_toFinPointed q A n) h hc hv
  obtain ⟨F, hF⟩ := exists_fibreLift (A := A) (ι₁ ≫ h) hc₁ (by rw [Category.assoc, ha, comp_const])
  refine ⟨F, ?_, fun h' ↦ ?_⟩
  · let h' : fibreAt q A n ⊗ Δ[1] ⟶ commutativeModulesOver q A :=
      Subcomplex.lift h (range_le_fibre _ _ _ ha)
    have hh : h' ≫ (commutativeModulesOver q A).ι = h := Subcomplex.lift_ι _ _
    refine ⟨h', ⟨?_, fun k ↦ ?_⟩, ?_, ?_⟩
    · exact (Category.assoc h' _ _).symm.trans
        ((congrArg (· ≫ toFinPointed q) hh).trans hc)
    · refine IsCoCartesianEdge.of_isPullback (isPullback_proj q A) ?_
      have e := stepMap_component hf _ (fibreIncl_toFinPointed q A n) h hc hv k
      rw [← hh, ← Category.assoc, SSet.yonedaEquiv_comp] at e
      exact e
    · rw [← cancel_mono (commutativeModulesOver q A).ι, Category.assoc, hh]
      exact stepMap_start hf _ (fibreIncl_toFinPointed q A n) (fibreIncl_toAlgebras q A n) h hc
        ha hv
    · rw [← cancel_mono (commutativeModulesOver q A).ι, Category.assoc, hh, Category.assoc]
      exact hF.symm
  · simp only [hF]
    exact hfam

end commutativeModulesOver

end InfinityCat
