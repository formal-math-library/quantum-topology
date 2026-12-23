import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CartesianOpposite
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CartesianPoint

/-!
# Restriction of scalars along a map with initial commas, as a pointwise right adjoint

Let `q : E ⟶ B` be a Cartesian fibration, `r : K ⟶ B` and `z : Z ⟶ K` a map whose commas have
initial vertices, for instance the points of an affine morphism of prestacks.  A family `N` over
`z ≫ r` has the transport `b` backwards along the initial arrows `γ : y ⟶ z (s y)` of `N (s y)`:
the restriction of scalars.  It comes with a vertical `ε` from `b` along `z` to `N`, and at each
`y` the composite of the value of `b` along `γ` with `ε` is Cartesian, which is the hypothesis
of the pointwise criterion for right adjoints.

## Main results

* `InfinityCat.exists_restricted_section`: the section with its counit and Cartesian composites.
* `InfinityCat.exists_pointwise_restriction`: with the criterion against coCartesian families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K Z B E : SSet.{u}}

/-- A map out of a triangle composes the classes of its sides. -/
theorem homMk_comp_of_map [Quasicategory E] {a b c : E _⦋0⦌} {x : Edge a b} {y : Edge b c}
    {w : Edge a c} (T : Δ[2] ⟶ E) (h₂ : SSet.yonedaEquiv (stdSimplex.δ 2 ≫ T) = x.edge)
    (h₀ : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ T) = y.edge)
    (h₁ : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ T) = w.edge) :
    Truncated.HomotopyCategory.homMk x.toTruncated ≫
        Truncated.HomotopyCategory.homMk y.toTruncated =
      Truncated.HomotopyCategory.homMk w.toTruncated :=
  (TwoCells.nonempty_compStruct_iff x y w).1 ⟨Edge.CompStruct.mk (SSet.yonedaEquiv T)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans h₂)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans h₀)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans h₁)⟩

/-- Two composable families of arrows are sides of a family of triangles over a given one. -/
theorem exists_composite_family {q : E ⟶ B} [InnerFibration q] {L : SSet.{u}} (x y : L ⊗ Δ[1] ⟶ E)
    (hxy : SSet.ι₁ ≫ x = SSet.ι₀ ≫ y) (τ : L ⊗ Δ[2] ⟶ B)
    (hx : L ◁ stdSimplex.δ 2 ≫ τ = x ≫ q) (hy : L ◁ stdSimplex.δ 0 ≫ τ = y ≫ q) :
    ∃ σ : L ⊗ Δ[2] ⟶ E, L ◁ stdSimplex.δ 2 ≫ σ = x ∧ L ◁ stdSimplex.δ 0 ≫ σ = y ∧
      σ ≫ q = τ := by
  let empty : ((⊥ : L.Subcomplex) : SSet.{u}) ⊗ Δ[2] ⟶ E :=
    { app := fun d ↦ ↾fun x ↦ (x.1.2 : False).elim
      naturality := fun d d' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim }
  have h : ∀ {T Y : SSet.{u}} (f g : ((⊥ : L.Subcomplex) : SSet.{u}) ⊗ T ⟶ Y), f = g :=
    fun f g => SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim
  obtain ⟨σ, -, hσ⟩ :=
    exists_triangle_family (p := q) ⊥ x y hxy τ hx hy empty (h _ _) (h _ _) (h _ _)
  exact ⟨σ, hσ⟩

/-- **The restricted section.** -/
theorem exists_restricted_section [Quasicategory K] [Quasicategory B] (q : E ⟶ B)
    [InnerFibration q] (hq : IsCoCartesianFibration (opFunctor.map q)) (r : K ⟶ B) (z : Z ⟶ K)
    (hz : ∀ y, ∃ u : (underObjects z y) _⦋0⦌, IsStronglyInitial u) (N : Z ⟶ E)
    (hN : N ≫ q = z ≫ r) :
    ∃ (s : K ⟶ Z) (g : K ⟶ (ihom Δ[1]).obj K) (hg₀ : g ≫ source K = 𝟙 K)
      (hg : g ≫ target K = s ≫ z) (b : K ⟶ E) (c : K ⊗ Δ[1] ⟶ E) (ε : Z ⊗ Δ[1] ⟶ E),
      (c ≫ q = toHomotopy g ≫ r ∧ SSet.ι₀ ≫ c = b ∧ SSet.ι₁ ≫ c = s ≫ N ∧
        ∀ k : K _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
          (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))) ∧
      (b ≫ q = r ∧ SSet.ι₀ ≫ ε = z ≫ b ∧ SSet.ι₁ ≫ ε = N ∧ ε ≫ q = fst _ _ ≫ z ≫ r) ∧
      ∀ y : K _⦋0⦌,
        SSet.leftAnodyne (pullback.lift
          (pullback.lift (𝟙 _) ((SSet.const y : Δ[0] ⟶ K) ≫ g) (by
            simp only [Category.id_comp, Category.assoc]
            rw [hg₀, Category.comp_id]))
          ((SSet.const y : Δ[0] ⟶ K) ≫ s)
          ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hg).trans (Category.assoc _ _ _).symm))) :
            Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z) ∧
        ∃ σ : Δ[2] ⟶ E,
          stdSimplex.δ 2 ≫ σ = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            toHomotopy ((SSet.const y : Δ[0] ⟶ K) ≫ g) ≫ b ∧
          stdSimplex.δ 0 ≫ σ = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            ((SSet.const y : Δ[0] ⟶ K) ≫ s) ▷ Δ[1] ≫ ε ∧
          σ ≫ q = lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 1) ≫
            toHomotopy ((SSet.const y : Δ[0] ⟶ K) ≫ g) ≫ r ∧
          SSet.IsCartesianEdge q (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ)) := by
  have : Quasicategory E := quasicategory_of_innerFibration q
  obtain ⟨s, g, hg₀, hg, η, hη₀, hη₁, ⟨π₂, hπ₂, hπ₀, hπ₁⟩, hanodyne, htriangle⟩ :=
    exists_initial_arrows z hz
  obtain ⟨c, hcq, hc₁, hcc⟩ := exists_cartesian_transport hq (s ≫ N) (toHomotopy g ≫ r)
    (by rw [Category.assoc, hN, ← Category.assoc s, ← hg, ← Category.assoc, ← comp_target])
  let b : K ⟶ E := SSet.ι₀ ≫ c
  have hbq : b ≫ q = r := by
    rw [Category.assoc, hcq, ← Category.assoc, ← comp_source, hg₀, Category.id_comp]
  -- the counit
  obtain ⟨P, hP₂, hP₀, hPq⟩ := exists_composite_family (q := q) (z ▷ Δ[1] ≫ c) (η ≫ N)
    (by rw [SSet.ι₁_comp_assoc, hc₁, reassoc_of% hη₀])
    (π₂ ≫ r) (by rw [reassoc_of% hπ₂, Category.assoc, hcq])
    (by rw [reassoc_of% hπ₀, Category.assoc, hN])
  let ε : Z ⊗ Δ[1] ⟶ E := Z ◁ stdSimplex.δ 1 ≫ P
  have hεq : ε ≫ q = fst _ _ ≫ z ≫ r := by
    rw [Category.assoc, hPq, reassoc_of% hπ₁]
  have corner : ∀ (i : Fin 3) (j : Fin 2) (k : Fin 3), i.succAbove j = k →
      lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Z ◁ stdSimplex.δ i ≫ P =
        lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ P := fun i j k h => by
    rw [lift_whiskerLeft_assoc, SSet.const_comp]
    refine congrArg (fun v => lift (𝟙 Z) (SSet.const v) ≫ P) ?_
    exact SSet.stdSimplex.ext _ _ fun l => h
  have hε₀ : SSet.ι₀ ≫ ε = z ≫ b := by
    rw [← SSet.ι₀_comp_assoc, ← hP₂]
    exact (corner 1 0 0 rfl).trans (corner 2 0 0 rfl).symm
  have hε₁ : SSet.ι₁ ≫ ε = N := by
    refine ((corner 1 1 2 rfl).trans (corner 0 1 2 rfl).symm).trans ?_
    rw [hP₀]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N) hη₁).trans (Category.id_comp _))
  refine ⟨s, g, hg₀, hg, b, c, ε, ⟨hcq, rfl, hc₁, hcc⟩, ⟨hbq, hε₀, hε₁, hεq⟩, fun y =>
    ⟨hanodyne y, ?_⟩⟩
  let k : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
  let v : Z _⦋0⦌ := s.app _ y
  let zv : K _⦋0⦌ := z.app _ v
  have hks : k ≫ s = SSet.const v := SSet.const_comp y s
  have hksz : k ≫ s ≫ z = SSet.const zv := by
    rw [← Category.assoc, hks, SSet.const_comp]
  let L : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let α : (Δ[1] : SSet.{u}) ⟶ K := lift (SSet.const y) (𝟙 _) ≫ toHomotopy g
  have hk : ∀ {T : SSet.{u}}, (k ▷ T) = lift (SSet.const y) (snd Δ[0] T) := fun {T} =>
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [whiskerRight_fst, lift_fst, k, SSet.comp_const]) (by simp)
  have hL : ∀ {Y : SSet.{u}} (G : K ⊗ Δ[1] ⟶ Y),
      L ≫ k ▷ Δ[1] ≫ G = lift (SSet.const y) (𝟙 _) ≫ G := fun G => by
    simp only [L, hk, comp_lift_assoc, SSet.comp_const, lift_snd]
  have hα : L ≫ toHomotopy (k ≫ g) = α := by rw [toHomotopy_comp, hL]
  -- the triangle
  obtain ⟨σ', hσ₂, hσ₀, hσq⟩ := exists_composite_family (q := q)
    (toHomotopy (k ≫ g) ≫ b) ((k ≫ s) ▷ Δ[1] ≫ ε)
    (by rw [← Category.assoc, ← comp_target, Category.assoc k g, hg, SSet.ι₀_comp_assoc, hε₀]
        simp only [Category.assoc])
    (Δ[0] ◁ stdSimplex.σ 1 ≫ toHomotopy (k ≫ g) ≫ r)
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, edge_δ_two_σ_one,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, hbq])
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, edge_δ_zero_σ_one, Category.assoc, hεq,
        whiskerRight_fst_assoc]
      have e : (Δ[0] : SSet.{u}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]) =
          fst _ _ ≫ SSet.ι₁ :=
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      rw [e, Category.assoc, ← Category.assoc SSet.ι₁, ← comp_target, Category.assoc k g, hg]
      simp only [Category.assoc])
  let σ : (Δ[2] : SSet.{u}) ⟶ E := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ σ'
  have hface : ∀ i : Fin 3, stdSimplex.δ i ≫ σ = L ≫ (Δ[0] ◁ stdSimplex.δ i ≫ σ') := fun i => by
    simp only [σ, L, comp_lift_assoc, lift_whiskerLeft_assoc, Category.comp_id, Category.id_comp]
    congr 2
  have hs₂ : stdSimplex.δ 2 ≫ σ = α ≫ b := by rw [hface, hσ₂, ← Category.assoc, hα]
  have hs₀ : stdSimplex.δ 0 ≫ σ = lift (SSet.const v) (𝟙 _) ≫ ε := by
    rw [hface, hσ₀, hks]
    simp only [L, lift_whiskerRight_assoc, SSet.comp_const]
  refine ⟨σ, by rw [hface, hσ₂], by rw [hface, hσ₀], ?_, ?_⟩
  · simp only [σ, Category.assoc, hσq, lift_whiskerLeft_assoc, Category.id_comp]
    rfl
  -- the vertices and edges of the comparison
  let o : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ Δ[1]) := fun i =>
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hcomp : ∀ {M Y : SSet.{u}} (G : M ⊗ Δ[1] ⟶ Y) (x : M _⦋0⦌) (i : Fin 2) (f : M ⟶ Y),
      lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G = f →
      o i ≫ lift (SSet.const x) (𝟙 Δ[1]) ≫ G = SSet.const (f.app _ x) := fun G x i f hf => by
    rw [← SSet.const_comp x f, ← hf, ← Category.assoc, ← Category.assoc]
    congr 1
  have hα₀ : o 0 ≫ α = SSet.const y := by
    refine (hcomp (toHomotopy g) y 0 (𝟙 K) ((comp_source g).symm.trans hg₀)).trans ?_
    rfl
  have hα₁ : o 1 ≫ α = SSet.const zv :=
    hcomp (toHomotopy g) y 1 (s ≫ z) ((comp_target g).symm.trans hg)
  obtain ⟨Eα, hEα⟩ := exists_edge_of_map (α ≫ b) (b.app _ y) (b.app _ zv)
    (by rw [reassoc_of% hα₀, SSet.const_comp]) (by rw [reassoc_of% hα₁, SSet.const_comp])
  obtain ⟨Eε, hEε⟩ := exists_edge_of_map (lift (SSet.const v) (𝟙 _) ≫ ε) (b.app _ zv) (N.app _ v)
    (hcomp ε v 0 (z ≫ b) hε₀) (hcomp ε v 1 N hε₁)
  obtain ⟨Cy, hCy⟩ := exists_edge_of_map (lift (SSet.const y) (𝟙 _) ≫ c) (b.app _ y) (N.app _ v)
    (hcomp c y 0 b rfl) (hcomp c y 1 (s ≫ N) hc₁)
  obtain ⟨Cz, hCz⟩ := exists_edge_of_map (lift (SSet.const zv) (𝟙 _) ≫ c) (b.app _ zv)
    (N.app _ (s.app _ zv)) (hcomp c zv 0 b rfl) (hcomp c zv 1 (s ≫ N) hc₁)
  obtain ⟨Es, hEs⟩ := exists_edge_of_map (α ≫ s ≫ N) (N.app _ v) (N.app _ (s.app _ zv))
    (by rw [reassoc_of% hα₀, SSet.const_comp]; rfl)
    (by rw [reassoc_of% hα₁, SSet.const_comp]; rfl)
  obtain ⟨Eη, hEη⟩ := exists_edge_of_map (lift (SSet.const v) (𝟙 _) ≫ η ≫ N)
    (N.app _ (s.app _ zv)) (N.app _ v)
    (hcomp (η ≫ N) v 0 (z ≫ s ≫ N) (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ N) hη₀).trans (Category.assoc _ _ _)))
    (hcomp (η ≫ N) v 1 N (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ N) hη₁).trans (Category.id_comp _)))
  have hEL : ∀ i : Fin 2, o i ≫ stdSimplex.δ 1 ≫ σ =
      SSet.const (![b.app _ y, N.app _ v] i) := by
    have e : ∀ (i : Fin 2) (j : Fin 3) (l : Fin 2), (1 : Fin 3).succAbove i = j.succAbove l →
        o i ≫ (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) = o l ≫ stdSimplex.δ j :=
      fun i j l h => by
        simp only [o, SSet.const_comp]
        exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun _ => h)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← Category.assoc, e 0 2 0 rfl, Category.assoc, hs₂, reassoc_of% hα₀, SSet.const_comp]
      rfl
    · rw [← Category.assoc, e 1 0 1 rfl, Category.assoc, hs₀]
      exact hcomp ε v 1 N hε₁
  obtain ⟨EL, hEL'⟩ := exists_edge_of_map (stdSimplex.δ 1 ≫ σ) (b.app _ y) (N.app _ v)
    (hEL 0) (hEL 1)
  let mk : ∀ {a a' : E _⦋0⦌}, Edge a a' → (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj E) a ⟶ Truncated.HomotopyCategory.mk a') :=
    fun e => Truncated.HomotopyCategory.homMk e.toTruncated
  have h₁ : mk Eα ≫ mk Eε = mk EL :=
    homMk_comp_of_map σ (by rw [hs₂, hEα]) (by rw [hs₀, hEε]) hEL'.symm
  have h₂ : mk Cz ≫ mk Eη = mk Eε := by
    refine homMk_comp_of_map (lift (SSet.const v) (𝟙 _) ≫ P) ?_ ?_ ?_
    · rw [hCz]
      refine congrArg SSet.yonedaEquiv ?_
      simp only [comp_lift_assoc, SSet.comp_const, Category.comp_id]
      calc _ = lift (SSet.const v) (𝟙 _) ≫ Z ◁ stdSimplex.δ 2 ≫ P := by
            simp only [lift_whiskerLeft_assoc, Category.id_comp]
        _ = _ := by
            rw [hP₂, lift_whiskerRight_assoc, SSet.const_comp]
    · rw [hEη]
      refine congrArg SSet.yonedaEquiv ?_
      simp only [comp_lift_assoc, SSet.comp_const, Category.comp_id]
      calc _ = lift (SSet.const v) (𝟙 _) ≫ Z ◁ stdSimplex.δ 0 ≫ P := by
            simp only [lift_whiskerLeft_assoc, Category.id_comp]
        _ = _ := by rw [hP₀]
    · rw [hEε]
      refine congrArg SSet.yonedaEquiv ?_
      simp only [ε, comp_lift_assoc, SSet.comp_const, Category.comp_id, lift_whiskerLeft_assoc,
        Category.id_comp]
  have h₃ : mk Eα ≫ mk Cz = mk Cy ≫ mk Es := by
    have key : ∀ (φ ψ : Δ[1] ⟶ Δ[1]) (x₁ x₂ : (Δ[1] : SSet.{u}) _⦋1⦌),
        SSet.yonedaEquiv φ = x₁ → SSet.yonedaEquiv ψ = x₂ →
        (α ▷ Δ[1] ≫ c).app _ (x₁, x₂) = SSet.yonedaEquiv (lift (φ ≫ α) ψ ≫ c) := by
      rintro φ ψ x₁ x₂ rfl rfl
      rw [← lift_whiskerRight_assoc, SSet.yonedaEquiv_comp]
      rfl
    have h01 : SSet.yonedaEquiv (𝟙 Δ[1]) = CatTransfer.intervalEdge.{u} 0 1 zero_le_one :=
      SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    have hcst : ∀ i : Fin 2, SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) :
        Δ[1] ⟶ Δ[1]) = CatTransfer.intervalEdge.{u} i i le_rfl := fun i =>
      SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    have hconst : ∀ i : Fin 2, lift α (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ c =
        α ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ c := fun i => by
      simp only [comp_lift_assoc, Category.comp_id, SSet.comp_const]
    have hpt : ∀ i : Fin 2, SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ α =
        (SSet.const (![y, zv] i) : Δ[1] ⟶ K) := fun i => by
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from _ ≫ o i from (SSet.comp_const _ _).symm, Category.assoc]
      fin_cases i
      · exact (congrArg (_ ≫ ·) hα₀).trans (SSet.comp_const _ _)
      · exact (congrArg (_ ≫ ·) hα₁).trans (SSet.comp_const _ _)
    obtain ⟨d, ⟨d₁⟩, ⟨d₂⟩⟩ := CatTransfer.exists_compStruct_square (α ▷ Δ[1] ≫ c) (e₀ := Eα)
      (e₁ := Cz) (f₀ := Cy) (f₁ := Es)
      (by
        rw [key _ _ _ _ h01 (hcst 0), hEα, Category.id_comp, hconst]
        rfl)
      (by
        rw [key _ _ _ _ (hcst 1) h01, hCz, hpt]
        rfl)
      (by
        rw [key _ _ _ _ (hcst 0) h01, hCy, hpt]
        rfl)
      (by
        rw [key _ _ _ _ h01 (hcst 1), hEs, Category.id_comp, hconst]
        exact congrArg (fun w => SSet.yonedaEquiv (α ≫ w)) hc₁)
    exact ((TwoCells.nonempty_compStruct_iff _ _ d).1 ⟨d₁⟩).trans
      ((TwoCells.nonempty_compStruct_iff _ _ d).1 ⟨d₂⟩).symm
  have h₄ : mk Es ≫ mk Eη = 𝟙 _ := by
    obtain ⟨T, hT₂, hT₀, hT₁⟩ := htriangle y
    refine (homMk_comp_of_map (w := Edge.id (N.app _ v)) (SSet.yonedaEquiv.symm T ≫ N)
      ?_ ?_ ?_).trans (Truncated.HomotopyCategory.homMk_id _) <;>
      rw [← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
    · rw [hT₂, hEs, ← SSet.yonedaEquiv_comp]
      simp only [α, Category.assoc]
    · rw [hT₀, hEη, ← SSet.yonedaEquiv_comp]
      simp only [v, Category.assoc]
    · rw [hT₁, ← SSet.yonedaEquiv_comp, SSet.const_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => E.map φ.op (N.app _ v)) (Subsingleton.elim _ _)
  have hEq : mk Cy ≫ mk (Edge.id _) = mk EL := by
    rw [show mk (Edge.id (N.app _ v)) = 𝟙 _ from Truncated.HomotopyCategory.homMk_id _,
      Category.comp_id, ← h₁, ← h₂, ← Category.assoc, h₃, Category.assoc, h₄, Category.comp_id]
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hEq
  refine isCartesianEdge_of_isCoCartesianEdge_op ?_
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  have h := IsCoCartesianEdge.long_of_triangle hq.1 (opObjEquiv.symm t.simplex)
    (by
      rw [op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl, t.d₀]
      convert isCoCartesianEdge_σ hq.1 (opObjEquiv.symm (N.app _ v)) using 1
      rw [op_σ]
      rfl)
    (by
      rw [op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl, t.d₂, hCy]
      exact hcc y)
  rw [op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl, t.d₁, hEL'] at h
  exact h

open sectionArrows in
/-- **Restriction of scalars is pointwise right adjoint to composition with `z`.**  The
restricted section comes with a counit that is universal, at every point, among arrows out of
families of coCartesian edges. -/
theorem exists_pointwise_restriction [Quasicategory K] [Quasicategory B] (q : E ⟶ B)
    [InnerFibration q] (hq : IsCoCartesianFibration (opFunctor.map q)) (r : K ⟶ B) (z : Z ⟶ K)
    (hz : ∀ y, ∃ u : (underObjects z y) _⦋0⦌, IsStronglyInitial u) (N : Z ⟶ E)
    (hN : N ≫ q = z ≫ r) :
    ∃ (b : K ⟶ E) (ε : Z ⊗ Δ[1] ⟶ E), b ≫ q = r ∧ SSet.ι₀ ≫ ε = z ≫ b ∧ SSet.ι₁ ≫ ε = N ∧
      ε ≫ q = fst _ _ ≫ z ≫ r ∧
      ∀ (a : K ⟶ E), a ≫ q = r → (∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e)) →
        ∀ (c : pullback (proj q a b) z ⟶ sectionArrows q (z ≫ a) N)
          (hc : c ≫ proj q (z ≫ a) N = pullback.snd _ z)
          (P : pullback (proj q a b) z ⊗ Δ[2] ⟶ E),
          P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ z ≫ r →
          (_ ◁ stdSimplex.δ 2) ≫ P = (β_ _ Δ[1]).hom ≫ arrow (pullback.fst (proj q a b) z) →
          (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ ε →
          (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ arrow c →
          ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
            (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K))) := by
  obtain ⟨s, g, hg₀, hg, b, _, ε, -, ⟨hbq, hε₀, hε₁, hεq⟩, hy⟩ :=
    exists_restricted_section q hq r z hz N hN
  refine ⟨b, ε, hbq, hε₀, hε₁, hεq, fun a haq ha c hc P hPq hP₂ hP₀ hP₁ y => ?_⟩
  obtain ⟨hv, σ, hσ₂, hσ₀, hσq, hσ⟩ := hy y
  have hm : SSet.leftFibrations (proj q a b) :=
    leftFibrations_proj_of_source (by rw [haq, hbq]) ha
  have hp : SSet.leftFibrations (proj q (z ≫ a) N) :=
    leftFibrations_proj_of_source (by rw [Category.assoc, haq, hN]) fun e => by
      rw [NatTrans.comp_app_apply]
      exact ha _
  have hPq' : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ z ≫ a ≫ q := by rw [hPq, haq]
  exact isWeakEquivalence_pairsPush_outArrows_of_isCartesianEdge (q := q) (a := a) (b := b)
    (a' := z ≫ a) (N := N) hm hp ha rfl hε₁ c hc hPq' hP₂ hP₀ hP₁ y
    ((SSet.const y : Δ[0] ⟶ K) ≫ g) ((SSet.const y : Δ[0] ⟶ K) ≫ s)
    (by rw [Category.assoc, hg₀, Category.comp_id]) (by rw [Category.assoc, hg, Category.assoc])
    hv σ hσ₂ hσ₀ (by rw [hσq, haq]) hσ

end InfinityCat
