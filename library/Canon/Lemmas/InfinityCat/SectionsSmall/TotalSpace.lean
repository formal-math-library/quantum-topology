import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SmallModelCells
import Canon.Lemmas.InfinityCat.SectionsSmall.Extensions

/-!
# Small fillers of the total space of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration to a quasicategory with small sets of simplices, all of
whose fibres have small fillers.  A filler of the boundary of a simplex lies over one of a small
set of simplices of `S`; contracting that simplex onto its last vertex and pushing along
coCartesian edges moves the filler into the fibre over the last vertex, and this reflects
homotopy, the edges at the last vertex being invertible.  So `X` has small fillers.

## Main results

* `InfinityCat.IsCoCartesianFibration.hasSmallFillers`: small fillers of the total space.
* `InfinityCat.hasSmallFillers_of_small`: a simplicial set with small sets of simplices has small
  fillers.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A simplicial set with small sets of simplices has small fillers. -/
theorem hasSmallFillers_of_small (hS : ∀ d, Small.{w} (S.obj d)) : HasSmallFillers.{w} S :=
  fun n σ => by
    have : Small.{w} (Δ[n + 1] ⟶ S) := small_hom_of_finite hS
    exact ⟨{f | (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ f = σ}, inferInstance,
      fun f hf => hf, fun f hf => ⟨f, hf, RelHomotopic.refl _ f⟩⟩

/-- The contraction onto the last vertex begins at the identity. -/
theorem ι₀_toLastVertex (n : ℕ) : ι₀ ≫ toLastVertex.{u} n = 𝟙 _ := by
  ext d b
  exact stdSimplex.ext _ _ fun l => (if_pos rfl :
    (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then stdSimplex.asOrderHom b l
      else Fin.last n) = stdSimplex.asOrderHom b l)

/-- The contraction onto the last vertex ends at that vertex. -/
theorem ι₁_toLastVertex (n : ℕ) :
    ι₁ ≫ toLastVertex.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext d b
  exact stdSimplex.ext _ _ fun l => (if_neg (by decide : (1 : Fin 2) ≠ 0) :
    (if stdSimplex.asOrderHom (endSimplex.{u} d 1) l = 0 then stdSimplex.asOrderHom b l
      else Fin.last n) = Fin.last n)

/-- **The total space of a coCartesian fibration over a small quasicategory has small fillers
when the fibres have.** -/
theorem IsCoCartesianFibration.hasSmallFillers [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p) (hS : ∀ d, Small.{w} (S.obj d))
    (hfib : ∀ s, HasSmallFillers.{w} (fibre p s : SSet.{u})) : HasSmallFillers.{w} X := by
  intro n σ
  have := hp.1
  let B : SSet.{u} := Δ[n + 1]
  let A : B.Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v : B _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    simp [A, B, boundary_obj_eq_univ]
  let last : B _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  let c : B ⊗ Δ[1] ⟶ B := toLastVertex (n + 1)
  have hbase : ∀ b : {b : B ⟶ S // A.ι ≫ b = σ ≫ p}, ∃ G : (A : SSet.{u}) ⊗ Δ[1] ⟶ X,
      G ≫ p = (A.ι ▷ Δ[1]) ≫ c ≫ b.1 ∧ ι₀ ≫ G = σ ∧
        ∀ k : (A : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p (homotopyTrace G k) := fun b =>
    hp.exists_coCartesian_homotopy σ _ (by
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_toLastVertex, Category.id_comp, b.2])
  choose G hGp hG₀ hGco using hbase
  have hend : ∀ b, Subcomplex.range (ι₁ ≫ G b) ≤ fibre p (b.1.app _ last) := fun b =>
    range_le_fibre _ _ _ (by
      rw [Category.assoc, hGp, ι₁_comp_assoc, ← Category.assoc ι₁]
      refine (congrArg (fun φ : B ⟶ B => A.ι ≫ φ ≫ b.1) (ι₁_toLastVertex (n + 1))).trans ?_
      ext d x
      exact NatTrans.naturality_apply b.1 _ _)
  choose R hR hRσ hRcov using fun b => hfib (b.1.app _ last) n (Subcomplex.lift _ (hend b))
  -- fillers over `b` are pushed along `G b` into the fibre over the last vertex
  let Push (b : {b : B ⟶ S // A.ι ≫ b = σ ≫ p}) (f : B ⟶ X)
      (r : B ⟶ (fibre p (b.1.app _ last) : SSet.{u})) : Prop :=
    A.ι ≫ f = σ ∧ f ≫ p = b.1 ∧ ∃ K : B ⊗ Δ[1] ⟶ X, (A.ι ▷ Δ[1]) ≫ K = G b ∧ ι₀ ≫ K = f ∧
      RelHomotopic A (ι₁ ≫ K) (r ≫ (fibre p (b.1.app _ last)).ι)
  have hswap : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫
      lift (snd Δ[1] B) (fst Δ[1] B) = ι₀ := by
    rw [comp_lift, lift_fst, lift_snd]
    rfl
  have ι₀_swap : ι₀ ≫ lift (snd B Δ[1]) (fst B Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) := by
    rw [comp_lift, ι₀_fst, ι₀_snd]
  have hpush : ∀ b f, A.ι ≫ f = σ → f ≫ p = b.1 → ∃ r ∈ R b, Push b f r := by
    intro b f hf hfp
    obtain ⟨l, hlG, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA
      (lift (snd _ _) (fst _ _) ≫ G b) f (lift (snd _ _) (fst _ _) ≫ c ≫ b.1) (by
        rw [← Category.assoc]
        exact (hG₀ b).trans hf.symm) (by
        rw [Category.assoc, hGp]
        rfl) (by
        rw [← Category.assoc, hfp, hswap, ← Category.assoc]
        exact ((congrArg (· ≫ b.1) (ι₀_toLastVertex (n + 1))).trans (Category.id_comp _)).symm)
      fun m v _ _ => by
        convert hGco b ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op v, hA _⟩ using 1
        refine congrArg SSet.yonedaEquiv (Eq.trans (Category.assoc _ _ _).symm ?_)
        rw [comp_lift, lift_fst, lift_snd]
    let K : B ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
    have hKG : (A.ι ▷ Δ[1]) ≫ K = G b := by
      ext d ⟨a, t⟩
      exact congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ X => φ.app d (t, a)) hlG
    have hK₀ : ι₀ ≫ K = f := by
      rw [← Category.assoc, ι₀_swap, hl₀]
    have hK₁ : Subcomplex.range (ι₁ ≫ K) ≤ fibre p (b.1.app _ last) := range_le_fibre _ _ _ (by
      simp only [K, Category.assoc, hlp]
      ext d x
      exact congrArg (fun φ : B ⟶ S => φ.app d x)
        (show ι₁ ≫ c ≫ b.1 = SSet.const (b.1.app _ last) by
          rw [← Category.assoc, ι₁_toLastVertex, const_comp]))
    obtain ⟨r, hr, hrel⟩ := hRcov b (Subcomplex.lift _ hK₁) (by
      rw [← cancel_mono (fibre p (b.1.app _ last)).ι, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι, ← ι₁_comp_assoc, hKG])
    refine ⟨r, hr, hf, hfp, K, hKG, hK₀, ?_⟩
    have h := hrel.comp (fibre p (b.1.app _ last)).ι
    rwa [Subcomplex.lift_ι] at h
  let T : Set (Σ b : {b : B ⟶ S // A.ι ≫ b = σ ≫ p}, R b) := {z | ∃ f, Push z.1 f z.2.1}
  have : Small.{w} (B ⟶ S) := small_hom_of_finite hS
  have : ∀ b, Small.{w} (R b) := hR
  refine ⟨Set.range fun z : T => z.2.choose, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact z.2.choose_spec.1
  let b : {b : B ⟶ S // A.ι ≫ b = σ ≫ p} := ⟨f ≫ p, by rw [← Category.assoc, hf]⟩
  obtain ⟨r, hr, hfr⟩ := hpush b f hf rfl
  let z : T := ⟨⟨b, r, hr⟩, f, hfr⟩
  refine ⟨_, ⟨z, rfl⟩, ?_⟩
  obtain ⟨-, -, K, hKG, hK₀, hKr⟩ := hfr
  obtain ⟨hgA, -, K', hK'G, hK'₀, hK'r⟩ := z.2.choose_spec
  obtain ⟨H, H₀, H₁, HA⟩ := RelHomotopic.trans hA hKr (hK'r.symm hA)
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_one A
    ((fst (A : SSet.{u}) Δ[1] ▷ Δ[1]) ≫ G b) K K' H
    (by rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp, hKG])
    (by rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp, hK'G])
    (by
      rw [HA, ← ι₁_comp_assoc, hKG]
      exact ι₁_comp_assoc _ _)
    H₀ H₁ fun m v hv => by
      have hlast : B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op v = last := by
        obtain ⟨i, hi⟩ := not_not.1 hv (Fin.last (n + 1))
        refine stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _) ?_
        change Fin.last (n + 1) ≤ stdSimplex.asOrderHom v (Fin.last (m + 1))
        exact hi ▸ (stdSimplex.asOrderHom v).monotone (Fin.le_last i)
      rw [hlast, ← show homotopyTrace (G b) ⟨last, hA _⟩ = homotopyTrace K' last from
        (congrArg (homotopyTrace · _) hK'G).symm.trans (homotopyTrace_whiskerRight _ _ _)]
      refine IsCoCartesianEdge.invStruct_of_degenerate (p := p) (hGco b _)
        (s := b.1.app _ last) ?_
      have hc : c.app (op ⦋1⦌) ((lift (SSet.const last) (𝟙 Δ[1])).app _
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) = B.σ 0 last :=
        stdSimplex.ext _ _ fun l => (ite_self _ :
          (if stdSimplex.asOrderHom (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) l = 0
            then Fin.last (n + 1) else Fin.last (n + 1)) = Fin.last (n + 1))
      refine (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ S => φ.app _
        ((lift (SSet.const (⟨last, hA _⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1])).app _
          (SSet.yonedaEquiv (𝟙 Δ[1])))) (hGp b)).trans ?_
      exact (congrArg (b.1.app _) hc).trans (NatTrans.naturality_apply b.1 _ _)
  refine ⟨ι₀ ≫ L, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hL₀, hK₀]
  · rw [← ι₀_comp_assoc, hL₁, hK'₀]
  · rw [← ι₀_comp_assoc, hLA, ι₀_comp_assoc, hG₀]
    exact congrArg (fst _ _ ≫ ·) hf.symm

end InfinityCat
