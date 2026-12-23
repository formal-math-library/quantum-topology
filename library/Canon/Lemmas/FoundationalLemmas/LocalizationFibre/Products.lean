import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Components
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The class `W^⊗` as the class of products of weak equivalences

In a symmetric monoidal ∞-category the fibre over `⟨n⟩` is the `n`-fold product of the underlying
∞-category. So every family of `n` weak equivalences occurs as the factors of an edge of `W^⊗`,
and if the weak equivalences are invertible, so is every edge of `W^⊗`, in which case the
localization is an equivalence.

## Main results

* `FoundationalLemmas.LocalizationFibre.exists_isTensorWeakEquivalence_of_family`.
* `FoundationalLemmas.LocalizationFibre.isInvertibleEdge_of_isTensorWeakEquivalence`.
* `FoundationalLemmas.LocalizationFibre.isEquivalence_loc_of_isInvertibleEdge`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet CobordismGeneral.Localisation

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

open Truncated (HomotopyCategory)

variable {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
  {W : (underlyingCategory p) _⦋1⦌ → Prop}

/-- Two 2-simplices of `N(Fin∗)` with the same first and last edge are equal. -/
private theorem twoSimplex_ext {τ τ' : finPointedNerve.{u} _⦋2⦌}
    (h₂ : finPointedNerve.δ 2 τ = finPointedNerve.δ 2 τ')
    (h₀ : finPointedNerve.δ 0 τ = finPointedNerve.δ 0 τ') : τ = τ' := by
  have a := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => z.down) h₂
  have b := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => z.down) h₀
  refine ULift.ext _ _ (ComposableArrows.ext₂ (congrArg (fun F => F.obj 0) a)
    (congrArg (fun F => F.obj 1) a) (congrArg (fun F => F.obj 1) b) ?_ ?_)
  · exact Functor.congr_hom a (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  · exact Functor.congr_hom b (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

section Faces

variable {X : SSet.{u}}

private theorem d2s1 (x : X _⦋1⦌) : X.δ 2 (X.σ 1 x) = x := δ_comp_σ_succ_apply 1 x

private theorem d1s1 (x : X _⦋1⦌) : X.δ 1 (X.σ 1 x) = x := δ_comp_σ_self_apply 1 x

private theorem d0s1 (x : X _⦋1⦌) : X.δ 0 (X.σ 1 x) = X.σ 0 (X.δ 0 x) :=
  δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl x

private theorem d0s0 (x : X _⦋1⦌) : X.δ 0 (X.σ 0 x) = x := δ_comp_σ_self_apply 0 x

private theorem d1s0 (x : X _⦋1⦌) : X.δ 1 (X.σ 0 x) = x := δ_comp_σ_succ_apply 0 x

private theorem d2s0 (x : X _⦋1⦌) : X.δ 2 (X.σ 0 x) = X.σ 0 (X.δ 1 x) :=
  δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) x

private theorem v1s0 (x : X _⦋0⦌) : X.δ 1 (X.σ 0 x) = x := δ_comp_σ_succ_apply 0 x

private theorem v0s0 (x : X _⦋0⦌) : X.δ 0 (X.σ 0 x) = x := δ_comp_σ_self_apply 0 x

private theorem dd02 (x : X _⦋2⦌) : X.δ 1 (X.δ 0 x) = X.δ 0 (X.δ 2 x) :=
  (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) x).symm

private theorem dd11 (x : X _⦋2⦌) : X.δ 1 (X.δ 1 x) = X.δ 1 (X.δ 2 x) :=
  δ_comp_δ_self_apply (i := (1 : Fin 2)) x

private theorem dd00 (x : X _⦋2⦌) : X.δ 0 (X.δ 1 x) = X.δ 0 (X.δ 0 x) :=
  (δ_comp_δ_self_apply (i := (0 : Fin 2)) x).symm

end Faces

private theorem finStarEdge_id_eq (n : ℕ) :
    finStarEdge.{u} (𝟙 (FinPointed.of n)) = finPointedNerve.σ 0 (finStarVertex n) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The composite with an edge over a degenerate edge lies over the same edge. -/
private theorem app_comp_right {a b c : O _⦋0⦌} {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (s : Edge.CompStruct f g h)
    (hg : p.app _ g.edge = finPointedNerve.σ 0 (p.app _ b)) :
    p.app _ h.edge = p.app _ f.edge := by
  have hτ : p.app _ s.simplex = finPointedNerve.σ 1 (p.app _ f.edge) := by
    refine twoSimplex_ext ?_ ?_
    · rw [d2s1, ← δ_naturality_apply p, s.d₂]
    · rw [d0s1, ← δ_naturality_apply p, s.d₀, hg, ← δ_naturality_apply p, f.tgt_eq]
  have h₁ := congrArg (finPointedNerve.δ 1) hτ
  rwa [d1s1, ← δ_naturality_apply p, s.d₁] at h₁

/-- The composite with an edge over a degenerate edge, on the left. -/
private theorem app_comp_left {a b c : O _⦋0⦌} {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (s : Edge.CompStruct f g h)
    (hf : p.app _ f.edge = finPointedNerve.σ 0 (p.app _ b)) :
    p.app _ h.edge = p.app _ g.edge := by
  have hτ : p.app _ s.simplex = finPointedNerve.σ 0 (p.app _ g.edge) := by
    refine twoSimplex_ext ?_ ?_
    · rw [d2s0, ← δ_naturality_apply p, s.d₂, hf, ← δ_naturality_apply p, g.src_eq]
    · rw [d0s0, ← δ_naturality_apply p, s.d₀]
  have h₁ := congrArg (finPointedNerve.δ 1) hτ
  rwa [d1s0, ← δ_naturality_apply p, s.d₁] at h₁

private theorem homMk_id_edge (x : O _⦋0⦌) :
    HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 _ :=
  Truncated.HomotopyCategory.homMk_id _

/-- Two edges into a relative product over one edge of the base with the same composites to the
factors are equal in the homotopy category. -/
theorem homMk_eq_of_components [Quasicategory O] {n : ℕ} {x y : O _⦋0⦌}
    {e : Fin n → O _⦋1⦌} (hP : InfinityCat.IsRelativeProduct p x e)
    {x' : Fin n → O _⦋0⦌} (q : ∀ i, Edge x (x' i)) (hq : ∀ i, (q i).edge = e i)
    (f f' : Edge y x) (hpf : p.app _ f.edge = p.app _ f'.edge)
    (h : ∀ i, HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk (q i).toTruncated =
      HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk (q i).toTruncated) :
    HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk f'.toTruncated := by
  choose k hk using fun i => InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk (q i).toTruncated)
  let s := fun i =>
    ((InfinityCat.TwoCells.nonempty_compStruct_iff f (q i) (k i)).2 (hk i).symm).some
  let s' := fun i =>
    ((InfinityCat.TwoCells.nonempty_compStruct_iff f' (q i) (k i)).2
      ((h i).symm.trans (hk i).symm)).some
  obtain ⟨V, h₂, h₀, h₁, -⟩ := FoundationalLemmas.InfinityOperad.exists_homotopy_of_components hP
    (fun i => (hq i) ▸ (q i).src_eq) f.edge f'.edge f.tgt_eq f'.tgt_eq
    (f.src_eq.trans f'.src_eq.symm) hpf (fun i => (s i).simplex) (fun i => (s' i).simplex)
    (fun i => (s i).d₂) (fun i => (s i).d₀.trans (hq i)) (fun i => (s' i).d₂)
    (fun i => (s' i).d₀.trans (hq i)) (fun i => (s i).d₁.trans (s' i).d₁.symm)
    (fun i => twoSimplex_ext
      (by rw [← δ_naturality_apply p, (s i).d₂, ← δ_naturality_apply p, (s' i).d₂, hpf])
      (by rw [← δ_naturality_apply p, (s i).d₀, ← δ_naturality_apply p, (s' i).d₀]))
  have := (InfinityCat.TwoCells.nonempty_compStruct_iff f (Edge.id x) f').1
    ⟨Edge.CompStruct.mk V h₂ (h₀.trans rfl) h₁⟩
  rwa [homMk_id_edge, Category.comp_id] at this

/-- Over the identity there is an edge into a relative product with prescribed composites to the
factors. -/
theorem exists_edge_over_id [Quasicategory O] {n : ℕ} {x y : O _⦋0⦌}
    {e : Fin n → O _⦋1⦌} (hP : InfinityCat.IsRelativeProduct p x e)
    (hpx : p.app _ x = finStarVertex n) (hpy : p.app _ y = finStarVertex n)
    {x' : Fin n → O _⦋0⦌} (q : ∀ i, Edge x (x' i)) (hq : ∀ i, (q i).edge = e i)
    (k : ∀ i, Edge y (x' i)) (hk : ∀ i, p.app _ (k i).edge = p.app _ (e i)) :
    ∃ g : Edge y x, p.app _ g.edge = finStarEdge (𝟙 (FinPointed.of n)) ∧
      ∀ i, Nonempty (Edge.CompStruct g (q i) (k i)) := by
  obtain ⟨g, h₁, h₀, hp, hT⟩ := FoundationalLemmas.InfinityOperad.exists_edge_of_components hP
    (fun i => (hq i) ▸ (q i).src_eq) (finPointedNerve.σ 0 (finStarVertex n))
    ((v1s0 _).trans hpy.symm) ((v0s0 _).trans hpx.symm)
    (fun i => (k i).edge) (fun i => (k i).src_eq)
    (fun i => by rw [(k i).tgt_eq, ← hq i, (q i).tgt_eq])
    (fun i => finPointedNerve.σ 0 (p.app _ (e i)))
    (fun i => by
      rw [d2s0, ← δ_naturality_apply p, ← hq i, (q i).src_eq, hpx])
    (fun i => d0s0 _)
    (fun i => (d1s0 _).trans (hk i).symm)
  refine ⟨Edge.mk g h₁ h₀, hp.trans (finStarEdge_id_eq n).symm, fun i => ?_⟩
  obtain ⟨T, hT₂, hT₀, hT₁, -⟩ := hT i
  exact ⟨Edge.CompStruct.mk T hT₂ (hT₀.trans (hq i).symm) hT₁⟩

/-- If the weak equivalences are invertible, so are the edges of `W^⊗`: products of invertible
edges are invertible. -/
theorem isInvertibleEdge_of_isTensorWeakEquivalence
    (hp : IsSymmetricMonoidalInfinityCategory p)
    (hW : ∀ w, W w → (underlyingCategory p).IsInvertibleEdge w)
    {e : O _⦋1⦌} (he : IsTensorWeakEquivalence p W e) : O.IsInvertibleEdge e := by
  have := quasicategory_of_innerFibrations_finPointedNerve p hp.2.1
  obtain ⟨n, hn, hall⟩ := he
  choose c c' w σ σ' hc hc' hcp hcp' hw hσ₂ hσ₀ hσ₂' hσ₀' hσ₁ using hall
  set a := O.δ 1 e
  set b := O.δ 0 e
  have ha : p.app _ a = finStarVertex n := by
    rw [δ_naturality_apply p, hn, finStarEdge_id_eq, v1s0]
  have hb : p.app _ b = finStarVertex n := by
    rw [δ_naturality_apply p, hn, finStarEdge_id_eq, v0s0]
  have hcs : ∀ i, O.δ 1 (c i) = a := fun i => by
    rw [← hσ₂' i, ← dd11, ← hσ₁ i, dd11, hσ₂ i]
  have hc's : ∀ i, O.δ 1 (c' i) = b := fun i => by
    rw [← hσ₀ i, dd02, hσ₂ i]
  let a' := fun i => O.δ 0 (c i)
  let b' := fun i => O.δ 0 (c' i)
  let E' : Edge a b := Edge.mk e rfl rfl
  let C : ∀ i, Edge a (a' i) := fun i => Edge.mk (c i) (hcs i) rfl
  let C' : ∀ i, Edge b (b' i) := fun i => Edge.mk (c' i) (hc's i) rfl
  let v : ∀ i, Edge (a' i) (b' i) := fun i => Edge.mk ((underlyingι p).app _ (w i))
    (by rw [← hσ₀' i, dd02, hσ₂' i])
    (by rw [← hσ₀' i, ← dd00, ← hσ₁ i, dd00, hσ₀ i])
  let d : ∀ i, Edge a (b' i) := fun i => Edge.mk (O.δ 1 (σ i))
    (by rw [dd11, hσ₂ i])
    (by rw [dd00, hσ₀ i])
  have e₁ := fun i => (InfinityCat.TwoCells.nonempty_compStruct_iff E' (C' i) (d i)).1
    ⟨Edge.CompStruct.mk (σ i) (hσ₂ i) (hσ₀ i) rfl⟩
  have e₂ := fun i => (InfinityCat.TwoCells.nonempty_compStruct_iff (C i) (v i) (d i)).1
    ⟨Edge.CompStruct.mk (σ' i) (hσ₂' i) (hσ₀' i) (hσ₁ i).symm⟩
  choose u hu₁ hu₂ hu₃ using fun i => show ∃ u : Edge (b' i) (a' i),
      HomotopyCategory.homMk (v i).toTruncated ≫ HomotopyCategory.homMk u.toTruncated = 𝟙 _ ∧
      HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk (v i).toTruncated = 𝟙 _ ∧
      p.app _ u.edge = finPointedNerve.σ 0 (p.app _ (b' i)) by
    have := (isInvertibleEdge_iff_isIso_homMk (v i)).1
      (InfinityCat.LocalizationExistence.isInvertibleEdge_app (underlyingι p) (hW _ (hw i)))
    obtain ⟨u, hu⟩ := InfinityCat.TwoCells.exists_homMk_eq
      (inv (HomotopyCategory.homMk (v i).toTruncated))
    have hvu : HomotopyCategory.homMk (v i).toTruncated ≫ HomotopyCategory.homMk u.toTruncated =
        𝟙 _ := by rw [hu, IsIso.hom_inv_id]
    refine ⟨u, hvu, by rw [hu, IsIso.inv_hom_id], ?_⟩
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (v i) u (Edge.id _)).2
      (hvu.trans (homMk_id_edge _).symm)
    have hv : p.app _ (v i).edge = finPointedNerve.σ 0 (finStarVertex 1) :=
      app_underlyingι p (w i)
    have hva : p.app _ (a' i) = finStarVertex 1 := by
      rw [← (v i).src_eq, δ_naturality_apply p, hv, v1s0]
    have hvb : p.app _ (b' i) = finStarVertex 1 := by
      rw [← (v i).tgt_eq, δ_naturality_apply p, hv, v0s0]
    rw [← app_comp_left s (hv.trans (congrArg _ hvb.symm))]
    change p.app _ (O.σ 0 (a' i)) = _
    rw [σ_naturality_apply p, hva, hvb]
  choose k hk using fun i => InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (C' i).toTruncated ≫ HomotopyCategory.homMk (u i).toTruncated)
  have hkp : ∀ i, p.app _ (k i).edge = p.app _ (c i) := fun i => by
    obtain ⟨s⟩ :=
      (InfinityCat.TwoCells.nonempty_compStruct_iff (C' i) (u i) (k i)).2 (hk i).symm
    exact (app_comp_right s (hu₃ i)).trans ((hcp' i).trans (hcp i).symm)
  have hPa := hp.2.2.2.1 n a c ha fun i => ⟨hcs i, hcp i, hc i⟩
  have hPb := hp.2.2.2.1 n b c' hb fun i => ⟨hc's i, hcp' i, hc' i⟩
  obtain ⟨g, hg, hgk⟩ := exists_edge_over_id hPa ha hb C (fun _ => rfl) k hkp
  have e₃ := fun i => (InfinityCat.TwoCells.nonempty_compStruct_iff g (C i) (k i)).1 (hgk i)
  obtain ⟨f, hf⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk E'.toTruncated ≫ HomotopyCategory.homMk g.toTruncated)
  obtain ⟨f', hf'⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk E'.toTruncated)
  have hfp : p.app _ f.edge = p.app _ (Edge.id a).edge := by
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff E' g f).2 hf.symm
    rw [app_comp_right s (by rw [hg, hb, finStarEdge_id_eq])]
    change p.app _ e = p.app _ (O.σ 0 a)
    rw [σ_naturality_apply p, ha, hn, finStarEdge_id_eq]
  have hfp' : p.app _ f'.edge = p.app _ (Edge.id b).edge := by
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff g E' f').2 hf'.symm
    rw [app_comp_right s (by rw [show E'.edge = e from rfl, ha, hn, finStarEdge_id_eq])]
    change p.app _ g.edge = p.app _ (O.σ 0 b)
    rw [σ_naturality_apply p, hb, hg, finStarEdge_id_eq]
  have k₁ := homMk_eq_of_components hPa C (fun _ => rfl) f (Edge.id a) hfp fun i => by
    rw [hf, homMk_id_edge, Category.id_comp,
      Category.assoc, e₃ i, hk i, ← Category.assoc, e₁ i, ← e₂ i, Category.assoc, hu₁ i,
      Category.comp_id]
  have k₂ := homMk_eq_of_components hPb C' (fun _ => rfl) f' (Edge.id b) hfp' fun i => by
    rw [hf', homMk_id_edge, Category.id_comp,
      Category.assoc, e₁ i, ← e₂ i, ← Category.assoc, e₃ i, hk i, Category.assoc, hu₂ i,
      Category.comp_id]
  exact (isInvertibleEdge_iff_isIso_homMk E').2 ⟨HomotopyCategory.homMk g.toTruncated,
    hf.symm.trans (k₁.trans (homMk_id_edge _)),
    hf'.symm.trans (k₂.trans (homMk_id_edge _))⟩

/-- A localization at invertible edges is an equivalence. -/
theorem isEquivalence_loc_of_isInvertibleEdge (hp : IsSymmetricMonoidalInfinityCategory p)
    (hW : ∀ w, W w → (underlyingCategory p).IsInvertibleEdge w)
    (L : SymmetricMonoidalLocalization p W) : InfinityCat.IsEquivalence L.loc := by
  have := quasicategory_of_innerFibrations_finPointedNerve p hp.2.1
  have := quasicategory_of_innerFibrations_finPointedNerve L.proj L.isIsofibration.1
  obtain ⟨T, hT, hlT⟩ := InfinityCat.exists_isEquivalence_of_isLocalizationAt
    (InfinityCat.isLocalizationAt_id_of_invertible (S := IsTensorWeakEquivalence p W)
      fun e he => isInvertibleEdge_of_isTensorWeakEquivalence hp hW he) L.isLocalization
  rw [Category.id_comp] at hlT
  exact hT.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv hlT)

/-- Every finite family of weak equivalences occurs as the factors of an edge of `W^⊗`. -/
theorem exists_isTensorWeakEquivalence_of_family (hp : IsSymmetricMonoidalInfinityCategory p)
    {n : ℕ}
    (w : Fin n → (underlyingCategory p) _⦋1⦌) (hw : ∀ i, W (w i)) :
    ∃ e : O _⦋1⦌, IsTensorWeakEquivalence p W e ∧ ∀ i (j : Fin 2), ∃ c : O _⦋1⦌,
      IsCocartesianEdge p c ∧ p.app _ c = finStarEdge (FinPointed.proj n i) ∧
      O.δ 1 c = O.δ j e ∧ O.δ 0 c = O.δ j ((underlyingι p).app _ (w i)) := by
  have := quasicategory_of_innerFibrations_finPointedNerve p hp.2.1
  have hone : ∀ i (j : Fin 2),
      p.app _ (O.δ j ((underlyingι p).app _ (w i))) = finStarVertex 1 := fun i j => by
    rw [δ_naturality_apply p, app_underlyingι]
    fin_cases j
    exacts [v0s0 (finStarVertex 1), v1s0 (finStarVertex 1)]
  obtain ⟨a, c, ha, hc⟩ := hp.2.2.2.2 n (fun i => O.δ 1 ((underlyingι p).app _ (w i)))
    fun i => hone i 1
  obtain ⟨b, c', hb, hc'⟩ := hp.2.2.2.2 n (fun i => O.δ 0 ((underlyingι p).app _ (w i)))
    fun i => hone i 0
  let C : ∀ i, Edge a (O.δ 1 ((underlyingι p).app _ (w i))) := fun i =>
    Edge.mk (c i) (hc i).1 (hc i).2.1
  let C' : ∀ i, Edge b (O.δ 0 ((underlyingι p).app _ (w i))) := fun i =>
    Edge.mk (c' i) (hc' i).1 (hc' i).2.1
  let v := fun i => Edge.mk' ((underlyingι p).app _ (w i))
  choose k hk using fun i => InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (C i).toTruncated ≫ HomotopyCategory.homMk (v i).toTruncated)
  let s := fun i =>
    ((InfinityCat.TwoCells.nonempty_compStruct_iff (C i) (v i) (k i)).2 (hk i).symm).some
  have hkp : ∀ i, p.app _ (k i).edge = p.app _ (c' i) := fun i => by
    rw [app_comp_right (s i) ?_]
    · exact (hc i).2.2.1.trans (hc' i).2.2.1.symm
    · rw [hone i 1]
      exact (app_underlyingι p (w i))
  obtain ⟨g, hg, hgk⟩ := exists_edge_over_id (hp.2.2.2.1 n b c' hb fun i =>
    ⟨(hc' i).1, (hc' i).2.2⟩) hb ha C' (fun _ => rfl) k hkp
  refine ⟨g.edge, ⟨n, hg, fun i => ?_⟩, fun i j => ?_⟩
  rotate_left
  · fin_cases j
    · exact ⟨c' i, (hc' i).2.2.2, (hc' i).2.2.1, (hc' i).1.trans g.tgt_eq.symm, (hc' i).2.1⟩
    · exact ⟨c i, (hc i).2.2.2, (hc i).2.2.1, (hc i).1.trans g.src_eq.symm, (hc i).2.1⟩
  obtain ⟨t⟩ := hgk i
  exact ⟨c i, c' i, w i, t.simplex, (s i).simplex, (hc i).2.2.2, (hc' i).2.2.2, (hc i).2.2.1,
    (hc' i).2.2.1, hw i, t.d₂, t.d₀, (s i).d₂, (s i).d₀, t.d₁.trans (s i).d₁.symm⟩

end FoundationalLemmas.LocalizationFibre
