import Canon.Lemmas.InfinityCat.Filtered.Totals
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Left fibrations over filtered bases whose problems are solvable

Let `B` be a Kan complex, `K` a simplicial set in which every finite diagram is joined to a
constant one by a homotopy, and `q : X ⟶ B ⊗ K` a left fibration in which every lifting problem
on the boundary of a simplex is solved after transport along `K`.  Then `X ⟶ B` is a weak
equivalence.  This is the converse of `SSet.Eventual.solvable_of_isWeakEquivalence`.

With `R ⟶ B` the Kan fibration glued from the finite simplicial subsets of `X`, a boundary in `R`
comes from a finite stage, a cone in `K` moves that stage into one fibre, and the solvable
problem found there has a filler that comes back along the homotopies.  So `R ⟶ B` is a trivial
fibration, and its section inverts `X ⟶ B` up to homotopy.

## Main results

* `SSet.Eventual.isWeakEquivalence_of_solvable`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet.Eventual

/-- Maps of the target of an anodyne extension over the base of a Kan fibration are homotopic
over it when their restrictions are. -/
theorem exists_homotopy_of_anodyne {A T R B : SSet.{u}} {π : R ⟶ B} [Fibration π] {η : A ⟶ T}
    (hη : anodyneExtensions η) {f g : T ⟶ R} (hfg : f ≫ π = g ≫ π) (H : A ⊗ Δ[1] ⟶ R)
    (hH : H ≫ π = fst _ _ ≫ η ≫ f ≫ π) (h₀ : ι₀ ≫ H = η ≫ f) (h₁ : ι₁ ≫ H = η ≫ g) :
    ∃ G : T ⊗ Δ[1] ⟶ R, ι₀ ≫ G = f ∧ ι₁ ≫ G = g ∧ G ≫ π = fst _ _ ≫ f ≫ π := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) η
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let e : T ⊗ (∂Δ[1] : SSet.{u}) ⟶ R :=
    (β_ _ _).hom ≫ HigherCat.boundaryOneTensorDesc f g
  have he₀ : endIncl T 0 ≫ e = f := by
    ext n x
    exact (if_pos rfl : (if (0 : Fin 2) = 0 then f.app n x else g.app n x) = _)
  have he₁ : endIncl T 1 ≫ e = g := by
    ext n x
    exact (if_neg (by decide) : (if (1 : Fin 2) = 0 then f.app n x else g.app n x) = _)
  have w : η ▷ (∂Δ[1] : SSet.{u}) ≫ e = A ◁ ∂Δ[1].ι ≫ H := by
    refine ends_hom_ext' fun ε => ?_
    fin_cases ε
    · refine Eq.trans ?_ (h₀.symm.trans (congrArg (· ≫ H) (endIncl_whiskerLeft A).1.symm))
      exact (congrArg (η ≫ ·) he₀)
    · refine Eq.trans ?_ (h₁.symm.trans (congrArg (· ≫ H) (endIncl_whiskerLeft A).2.symm))
      exact (congrArg (η ≫ ·) he₁)
  let d : sq.pt ⟶ R := sq.isPushout.desc e H w
  have hd : CommSq d sq.ι π (fst T Δ[1] ≫ f ≫ π) := by
    refine ⟨sq.isPushout.hom_ext ?_ ?_⟩
    · rw [sq.isPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      refine ends_hom_ext' fun ε => ?_
      fin_cases ε
      · exact (congrArg (· ≫ π) he₀)
      · exact (congrArg (· ≫ π) he₁).trans hfg.symm
    · rw [sq.isPushout.inr_desc_assoc, hH, Functor.PushoutObjObj.inr_ι_assoc]
      exact (whiskerRight_fst_assoc η _ _).symm
  have : HasLiftingProperty sq.ι π :=
    anodyneExtensions_pushoutObjObjι' sq hη _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hG : sq.ι ≫ hd.lift = d := hd.fac_left
  have hl : T ◁ ∂Δ[1].ι ≫ hd.lift = e := by
    have h := congrArg (sq.inl ≫ ·) hG
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq.isPushout.inl_desc _ _ _)
  refine ⟨hd.lift, ?_, ?_, hd.fac_right⟩
  · exact (congrArg (endIncl T 0 ≫ ·) hl).trans he₀
  · exact (congrArg (endIncl T 1 ≫ ·) hl).trans he₁

/-- A filler moves back along a homotopy over the base of a Kan fibration. -/
theorem exists_filler_of_homotopy {M N R B : SSet.{u}} {π : R ⟶ B} [Fibration π] {i : M ⟶ N}
    [Mono i] {v : N ⟶ B} {H : M ⊗ Δ[1] ⟶ R} (hH : H ≫ π = fst _ _ ≫ i ≫ v)
    (h : ∃ w : N ⟶ R, i ≫ w = ι₁ ≫ H ∧ w ≫ π = v) :
    ∃ w : N ⟶ R, i ≫ w = ι₀ ≫ H ∧ w ≫ π = v := by
  obtain ⟨w, hw, hwv⟩ := h
  obtain ⟨G, hG, hiG, -⟩ := HigherCat.exists_lift_cylinder_of_mono i (fst N Δ[1] ≫ v) H 1 w
    (hH.trans (whiskerRight_fst_assoc i _ _).symm)
    (by rw [hwv, lift_fst_assoc, Category.id_comp]) hw
  exact ⟨ι₀ ≫ G, by rw [← hiG, ι₀_comp_assoc],
    by rw [Category.assoc, hG, ι₀_fst_assoc]⟩

/-- Over a Kan complex and a filtered base, a left fibration in which all problems on boundaries
of simplices are solvable is weakly equivalent to the Kan complex. -/
theorem isWeakEquivalence_of_solvable {X B K : SSet.{u}} [KanComplex B] {q : X ⟶ B ⊗ K}
    (hq : leftFibrations q)
    (hK : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K), ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hsolv : ∀ (d : ℕ) (σ : Δ[d] ⟶ B) (k : K _⦋0⦌) (u : (∂Δ[d] : SSet.{u}) ⟶ X),
      u ≫ q = lift (∂Δ[d].ι ≫ σ) (const k) → Solvable q ∂Δ[d].ι σ k u) :
    HigherCat.IsWeakEquivalence (q ≫ fst _ _) := by
  let p : X ⟶ B := q ≫ fst _ _
  obtain ⟨R, pR, toR, hfib, htoRp, hlift, hfin⟩ := exists_finite_replacement p
  -- fillers of solvable problems
  have hback : ∀ {d : ℕ} {σ : Δ[d] ⟶ B} {k : K _⦋0⦌} {u : (∂Δ[d] : SSet.{u}) ⟶ X},
      Solvable q ∂Δ[d].ι σ k u → ∃ w : Δ[d] ⟶ R, ∂Δ[d].ι ≫ w = u ≫ toR ∧ w ≫ pR = σ := by
    intro d σ k u h
    induction h with
    | base w hw =>
      exact ⟨w ≫ toR, (Category.assoc _ _ _).symm, by
        rw [Category.assoc, htoRp]; simp [p, reassoc_of% hw]⟩
    | step e H hH h₀ _ ih =>
      obtain ⟨w, hw, hwσ⟩ := exists_filler_of_homotopy (π := pR) (i := ∂Δ[_].ι)
        (v := σ) (H := H ≫ toR) (by rw [Category.assoc, htoRp]; simp [p, reassoc_of% hH])
        (by simpa using ih)
      exact ⟨w, by rw [hw, ← h₀, Category.assoc], hwσ⟩
  -- `R ⟶ B` is a trivial fibration
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp pR := by
    rw [rlp_monomorphisms]
    intro A₀ B₀ j hj
    obtain ⟨d⟩ := hj
    refine ⟨fun {a σ} sq => ⟨⟨?_⟩⟩⟩
    refine Classical.choice ?_
    have : ((⊥ : (∂Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}).Finite := inferInstance
    obtain ⟨D, uD, T, η, ι, t, -, hη, hηι, htι, -⟩ := hfin _ _
      (⊥ : (∂Δ[d] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _) a
      (Subcomplex.isInitialBot.hom_ext _ _)
    -- transport the stage into one fibre
    obtain ⟨k, H, hH₀, hH₁⟩ := hK _ (D.1.ι ≫ q ≫ snd _ _)
    obtain ⟨G, hG, -, hG₀⟩ := hq.exists_homotopy_lift (⊥ : (D.1 : SSet.{u}).Subcomplex).ι
      (lift (fst _ _ ≫ D.1.ι ≫ p) H)
      ((⊥ : (D.1 : SSet.{u}).Subcomplex).ι ▷ _ ≫ fst _ _ ≫ D.1.ι) D.1.ι
      (by ext n ⟨⟨_, hx⟩, _⟩ <;> exact hx.elim)
      (by
        apply CartesianMonoidalCategory.hom_ext
        · simp [p]
        · simp [hH₀])
      (by ext n ⟨_, hx⟩; exact hx.elim)
    have hπ : η ≫ ι ≫ pR = D.1.ι ≫ p := by rw [reassoc_of% hηι, htoRp]
    obtain ⟨l, hl, hlq⟩ := exists_extension_anodyne hq hη (ι ≫ pR) k (ι₁ ≫ G)
      (by rw [Category.assoc, hG, comp_lift, ι₁_fst_assoc, hH₁, hπ])
    have hlp : (l ≫ toR) ≫ pR = ι ≫ pR := by
      rw [Category.assoc, htoRp]; simp [p, reassoc_of% hlq]
    obtain ⟨Γ, hΓ₀, hΓ₁, hΓ⟩ := exists_homotopy_of_anodyne (π := pR) hη hlp.symm (G ≫ toR)
      (by rw [Category.assoc, htoRp, hπ]; simp [p, reassoc_of% hG])
      (by rw [reassoc_of% hG₀, hηι]) (by rw [reassoc_of% hl])
    have hu : (t ≫ l) ≫ q = lift (∂Δ[d].ι ≫ σ) (const k) := by
      rw [Category.assoc, hlq, comp_lift, comp_const, ← sq.w, ← htι, Category.assoc]
    obtain ⟨w, hw, hwσ⟩ := exists_filler_of_homotopy (π := pR) (i := ∂Δ[d].ι) (v := σ)
      (H := t ▷ Δ[1] ≫ Γ) (by
        rw [Category.assoc, hΓ, whiskerRight_fst_assoc, ← sq.w, ← htι, Category.assoc])
      (by
        obtain ⟨w, hw, hwσ⟩ := hback (hsolv d σ k (t ≫ l) hu)
        exact ⟨w, by rw [hw, Category.assoc, ι₁_comp_assoc, hΓ₁], hwσ⟩)
    exact ⟨⟨w, by rw [hw, ι₀_comp_assoc, hΓ₀, htι], hwσ⟩⟩
  -- a section inverts the factorisation of `p`
  let data := MorphismProperty.functorialFactorizationData J.{u}.rlp.llp J.{u}.rlp
  let ηX : X ⟶ data.Z.obj (Arrow.mk p) := data.i.app (Arrow.mk p)
  let πX : data.Z.obj (Arrow.mk p) ⟶ B := data.p.app (Arrow.mk p)
  have hfac : ηX ≫ πX = p := data.fac_app
  have hηX : anodyneExtensions ηX := data.hi _
  have : Fibration πX := (HomotopicalAlgebra.fibration_iff _).2 (data.hp _)
  have : KanComplex (data.Z.obj (Arrow.mk p)) := by
    have h : Fibration (πX ≫ terminal.from B) := inferInstance
    exact (isFibrant_iff_of_isTerminal (πX ≫ terminal.from B) terminalIsTerminal).2 h
  obtain ⟨g, hg, hgπ⟩ := hlift _ πX ηX hfac
  have := htriv (⊥ : B.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq₀ : CommSq (Subcomplex.isInitialBot.to R) (⊥ : B.Subcomplex).ι pR (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s : B ⟶ R := sq₀.lift
  have hs : s ≫ pR = 𝟙 B := sq₀.fac_right
  have hsR : (p ≫ s) ≫ pR = toR ≫ pR := by
    rw [Category.assoc, hs, Category.comp_id, htoRp]
  have hend : HigherCat.HomotopyClass.mk (p ≫ s) = HigherCat.HomotopyClass.mk toR := by
    obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : X.Subcomplex)
      (fst _ Δ[1] ≫ Subcomplex.isInitialBot.to _) (p ≫ s) toR
      (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    let U := (⊥ : X.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    have hends : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (j : Fin 2),
        (x, endSimplex n j) ∈ U.obj n := fun n x j =>
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    have := htriv U.ι (MorphismProperty.monomorphisms.infer_property _)
    have sq₁ : CommSq f U.ι pR (fst X Δ[1] ≫ p) := ⟨by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, τ⟩, hxτ⟩ => ?_
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hxτ
      · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases j
        · refine (congrArg (pR.app n) (hf₀ n _ rfl)).trans ?_
          exact congrArg (fun φ : X ⟶ B => φ.app n x) (hsR.trans htoRp)
        · refine (congrArg (pR.app n) (hf₁ n _ rfl)).trans ?_
          exact congrArg (fun φ : X ⟶ B => φ.app n x) htoRp
      · exact h.elim⟩
    refine HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk sq₁.lift
      ?_ ?_ (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim))
    · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact (congrArg (fun φ => φ.app n ⟨(x, endSimplex n 0), hends n x 0⟩) sq₁.fac_left).trans
        (hf₀ n _ rfl)
    · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact (congrArg (fun φ => φ.app n ⟨(x, endSimplex n 1), hends n x 1⟩) sq₁.fac_left).trans
        (hf₁ n _ rfl)
  have hwe := HigherCat.IsWeakEquivalence.of_anodyneExtensions hηX
  rw [show q ≫ fst _ _ = ηX ≫ πX from hfac.symm]
  refine hwe.comp (HigherCat.isWeakEquivalence_of_homotopyInverse πX (s ≫ g) ?_ ?_)
  · refine (hwe (data.Z.obj (Arrow.mk p))).1 ?_
    rw [HigherCat.HomotopyClass.precomp_mk, HigherCat.HomotopyClass.precomp_mk,
      reassoc_of% hfac, Category.comp_id, ← hg, ← Category.assoc]
    exact HigherCat.HomotopyClass.mk_comp_congr_left hend g
  · rw [Category.assoc, hgπ, hs]

end SSet.Eventual
