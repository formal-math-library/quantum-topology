import Canon.Lemmas.InfinityCat.GenerationDetects.Boxes
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Left fibrations with strongly initial vertices over the same vertex

Two left fibrations with strongly initial vertices over the same vertex of the base are retracts
of each other up to homotopy over the base: the contractions to the initial vertices are lifted.
So the slice under a diagram with colimit `d` and the slice under `d` have the same lifting
properties.

## Main results

* `InfinityCat.exists_retract_of_isStronglyInitial`: the retraction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {S M D : SSet.{u}}

/-- A contraction to the vertex `s`, pushed to the base, lifts to a left fibration from every
vertex over the image of `s`; its end is a map over the base which sends `s` to that vertex. -/
theorem exists_map_of_contraction {π : S ⟶ D} {π' : M ⟶ D} (hπ' : SSet.leftFibrations π')
    {s : S _⦋0⦌} {m : M _⦋0⦌} (hsm : π.app _ s = π'.app _ m) (h : S ⊗ Δ[1] ⟶ S)
    (h₀ : ι₀ ≫ h = SSet.const s) (h₁ : ι₁ ≫ h = 𝟙 S)
    (hs : CartesianMonoidalCategory.lift (SSet.const s) (𝟙 Δ[1]) ≫ h = SSet.const s) :
    ∃ L : S ⊗ Δ[1] ⟶ M, ι₀ ≫ L = SSet.const m ∧ L ≫ π' = h ≫ π ∧
      (ι₁ ≫ L) ≫ π' = π ∧ (ι₁ ≫ L).app _ s = m := by
  have : Mono (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) :=
    (IsSplitMono.mk' ⟨stdSimplex.isTerminalObj₀.from S,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩).mono
  obtain ⟨L, hLπ, hLs, hL₀⟩ := hπ'.exists_homotopy_lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
    (h ≫ π) (SSet.const m) (SSet.const m)
    (by
      have e : ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ Δ[1]) =
          snd _ _ ≫ CartesianMonoidalCategory.lift (SSet.const s) (𝟙 Δ[1]) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [const_comp, e, Category.assoc, reassoc_of% hs, const_comp, comp_const, hsm])
    (by rw [const_comp, ← Category.assoc, h₀, const_comp, hsm])
    (by rw [comp_const, comp_const])
  refine ⟨L, hL₀, hLπ, by rw [Category.assoc, hLπ, ← Category.assoc, h₁, Category.id_comp], ?_⟩
  have e := congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ M => φ.app (op ⦋0⦌)
    ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))) hLs
  exact (congrArg (fun z => L.app (op ⦋0⦌) ((z, stdSimplex.obj₀Equiv.symm 1)))
    (InfinityCat.const_app_zero (X := Δ[0]) s (stdSimplex.obj₀Equiv.symm 0)).symm).trans
      (e.trans (InfinityCat.const_app_zero m _))

/-- A left fibration with a strongly initial vertex is a retract up to homotopy over the base of
every left fibration with a strongly initial vertex over the same vertex. -/
theorem exists_retract_of_isStronglyInitial {π : S ⟶ D} {π' : M ⟶ D}
    (hπ : SSet.leftFibrations π) (hπ' : SSet.leftFibrations π') {s : S _⦋0⦌} {m : M _⦋0⦌}
    (hs : IsStronglyInitial s) (hm : IsStronglyInitial m) (hsm : π.app _ s = π'.app _ m) :
    ∃ (Φ : S ⟶ M) (Ψ : M ⟶ S) (H : S ⊗ Δ[1] ⟶ S), Φ ≫ π' = π ∧ Ψ ≫ π = π' ∧
      ι₀ ≫ H = Φ ≫ Ψ ∧ ι₁ ≫ H = 𝟙 S ∧ H ≫ π = fst _ _ ≫ π := by
  obtain ⟨h, h₀, h₁, hh⟩ := hs.exists_contraction
  obtain ⟨k, k₀, k₁, hk⟩ := hm.exists_contraction
  obtain ⟨L, L₀, Lπ, Φπ, -⟩ := exists_map_of_contraction hπ' hsm h h₀ h₁ hh
  obtain ⟨K, -, -, Ψπ, Ψm⟩ := exists_map_of_contraction hπ hsm.symm k k₀ k₁ hk
  refine ⟨ι₁ ≫ L, ι₁ ≫ K, ?_⟩
  -- two lifts of the contraction with the same start
  let E : (S ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (⊥ : S.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : (S ⊗ Δ[1] : SSet.{u}).Subcomplex)
    (SSet.const s : ((⊥ : (S ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ S)
    (L ≫ ι₁ ≫ K) h (by ext d ⟨x, hx⟩; exact hx.elim) (by ext d ⟨x, hx⟩; exact hx.elim)
  let r : (E : SSet.{u}) ⊗ Δ[1] ⟶ (((⊥ : (S ⊗ Δ[1] : SSet.{u}).Subcomplex).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) : SSet.{u}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ E.ι ≫ fst _ _) (snd _ _))
      (fst _ _ ≫ E.ι ≫ snd _ _)) (by
        rintro d _ ⟨⟨⟨q, hq⟩, t⟩, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hq).imp id fun h => h.elim))
  have hcases : ∀ {d} (q : (S ⊗ Δ[1] : SSet.{u}).obj d), q ∈ E.obj d →
      q.2 = endSimplex d 0 ∨ q.2 = endSimplex d 1 := fun q hq => by
    obtain hq | hq := (Subcomplex.mem_unionProd_iff _ _ _).1 hq
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary hq
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      exacts [Or.inl hi, Or.inr hi]
    · exact hq.elim
  have hf : ∀ d q t (hq : q ∈ E.obj d),
      (q.2 = endSimplex d 0 → (r ≫ f).app d (⟨q, hq⟩, t) = (L ≫ ι₁ ≫ K).app d (q.1, t)) ∧
      (q.2 = endSimplex d 1 → (r ≫ f).app d (⟨q, hq⟩, t) = h.app d (q.1, t)) := fun d q t hq =>
    ⟨fun e => hf₀ d (r.app d (⟨q, hq⟩, t)) e, fun e => hf₁ d (r.app d (⟨q, hq⟩, t)) e⟩
  have hΛ : (L ≫ ι₁ ≫ K) ≫ π = h ≫ π := by rw [Category.assoc, Ψπ, Lπ]
  have hst : ι₀ ≫ L ≫ ι₁ ≫ K = SSet.const s := by
    rw [← Category.assoc, L₀, const_comp, Ψm]
  obtain ⟨G, Gπ, GE, -⟩ := hπ.exists_homotopy_lift E.ι
    ((fst S Δ[1] ▷ Δ[1]) ≫ h ≫ π) (r ≫ f) (SSet.const s)
    (by
      ext d ⟨⟨q, hq⟩, t⟩
      change π.app d ((r ≫ f).app d (⟨q, hq⟩, t)) = π.app d (h.app d (q.1, t))
      obtain e | e := hcases q hq
      · rw [(hf d q t hq).1 e]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hΛ d)
          ((q.1, t) : (S ⊗ Δ[1] : SSet.{u}).obj d)
      · rw [(hf d q t hq).2 e])
    (by rw [const_comp, ι₀_comp_assoc, ← Category.assoc ι₀, h₀, const_comp, comp_const])
    (by
      ext d ⟨q, hq⟩
      refine Eq.trans ?_ (show (r ≫ f).app d (⟨q, hq⟩, endSimplex d 0) = _ from rfl)
      obtain e | e := hcases q hq
      · rw [(hf d q _ hq).1 e]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hst d) q.1).symm
      · rw [(hf d q _ hq).2 e]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) q.1).symm)
  have hend : ∀ d (y : S.obj d) (j : Fin 2), ((y, endSimplex d j) : (S ⊗ Δ[1]).obj d) ∈ E.obj d :=
    fun d y j => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨ι₁ ≫ G, Φπ, Ψπ, ?_, ?_, ?_⟩
  · ext d y
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app GE d)
      ((⟨(y, endSimplex d 0), hend d y 0⟩, endSimplex d 1) :
        ((E : SSet.{u}) ⊗ Δ[1]).obj d)).trans ?_
    exact (hf d _ _ (hend d y 0)).1 rfl
  · ext d y
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app GE d)
      ((⟨(y, endSimplex d 1), hend d y 1⟩, endSimplex d 1) :
        ((E : SSet.{u}) ⊗ Δ[1]).obj d)).trans ?_
    refine ((hf d _ _ (hend d y 1)).2 rfl).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) y
  · rw [Category.assoc, Gπ, ι₁_comp_assoc, ← Category.assoc ι₁, h₁, Category.id_comp]

end InfinityCat
