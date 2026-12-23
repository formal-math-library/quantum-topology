import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.Straightening.VerticalEquivalences

/-!
# Maps of coCartesian fibrations that are bijective on fibres

Let `p : E ⟶ A` and `c : C ⟶ B` be coCartesian fibrations, `i : A ⟶ B` and `w : E ⟶ C` a map over
`i` that preserves coCartesian edges and is bijective on the simplices over each vertex of `A`.
Then a simplex of `C` over a simplex of `A` is, relative to a lift of its boundary up to vertical
equivalences, vertically equivalent to the image of a simplex of `E`.

The problem is pushed by coCartesian transport to the fibre over the last vertex, solved there, and
pulled back by lifting homotopies from the end `1`, along prisms whose last edges are vertical.

## Main results

* `InfinityCat.Straightening.exists_lift_verticalEquivalence`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Straightening

open VerticalEquivalence

variable {X T K L : SSet.{u}}

/-- The inclusion of the end `ε` of a cylinder `Δ[1] ⊗ K`. -/
noncomputable abbrev timeEnd (ε : Fin 2) (K : SSet.{u}) : K ⟶ Δ[1] ⊗ K :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 K)

/-- The inclusions of the ends commute with maps. -/
@[reassoc]
theorem timeEnd_whiskerLeft (ε : Fin 2) (f : K ⟶ L) :
    timeEnd ε K ≫ Δ[1] ◁ f = f ≫ timeEnd ε L := by
  ext : 1
  · simp only [Category.assoc, whiskerLeft_fst, lift_fst, SSet.comp_const]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, Category.id_comp,
      Category.comp_id]

/-- In a square with coCartesian sides in the first direction, if the side at the start of this
direction is coCartesian then so is the side at its end. -/
theorem isCoCartesianEdge_timeEnd_one {p : X ⟶ T} (hp : IsCoCartesianFibration p)
    (G : Δ[1] ⊗ Δ[1] ⟶ X)
    (hc : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ G)))
    (h₀ : IsCoCartesianEdge p (SSet.yonedaEquiv (timeEnd 0 Δ[1] ≫ G))) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (timeEnd 1 Δ[1] ≫ G)) := by
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let t₁ : X _⦋2⦌ :=
    G.app _ (((Δ[1] : SSet.{u}).σ 0 e, (Δ[1] : SSet.{u}).σ 1 e) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _)
  let t₂ : X _⦋2⦌ :=
    G.app _ (((Δ[1] : SSet.{u}).σ 1 e, (Δ[1] : SSet.{u}).σ 0 e) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _)
  have key : ∀ (a b a' b' : (Δ[1] : SSet.{u}) _⦋1⦌), a = a' → b = b' →
      G.app _ ((a, b) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _) =
        G.app _ ((a', b') : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _) := by
    rintro a b _ _ rfl rfl
    rfl
  have hδ : ∀ (a b : (Δ[1] : SSet.{u}) _⦋2⦌) (i : Fin 3),
      X.δ i (G.app _ ((a, b) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _)) =
        G.app _ (((Δ[1] : SSet.{u}).δ i a, (Δ[1] : SSet.{u}).δ i b) :
          (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _) := fun a b i =>
    (δ_naturality_apply G i _).symm
  have hend : ∀ ε, SSet.yonedaEquiv (timeEnd ε Δ[1] ≫ G) =
      G.app _ (((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε), e) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _) := fun ε => by
    refine key _ _ _ _ ?_ rfl
    exact stdSimplex.ext _ _ fun i => rfl
  have hcomp : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌,
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ G) =
        G.app _ ((e, (Δ[1] : SSet.{u}).σ 0 k) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj _) := fun k => by
    refine key _ _ _ _ rfl ?_
    change (Δ[1] : SSet.{u}).map _ k = (Δ[1] : SSet.{u}).map _ k
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  have a₂ : X.δ 2 t₁ = SSet.yonedaEquiv (timeEnd 0 Δ[1] ≫ G) := by
    rw [hδ, hend]
    refine key _ _ _ _ ?_ (δ_comp_σ_succ_apply (n := 1) 1 e)
    exact (δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e).trans
      (congrArg _ stdSimplex_δ_one_id)
  have a₀ : X.δ 0 t₁ = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const ((Δ[1] : SSet.{u}).δ 0 e)) ≫ G) := by
    rw [hδ, hcomp]
    exact key _ _ _ _ (δ_comp_σ_self_apply (n := 1) 0 e)
      (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e)
  have b₂ : X.δ 2 t₂ = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const ((Δ[1] : SSet.{u}).δ 1 e)) ≫ G) := by
    rw [hδ, hcomp]
    exact key _ _ _ _ (δ_comp_σ_succ_apply (n := 1) 1 e)
      (δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)
  have b₁ : X.δ 1 t₂ = X.δ 1 t₁ := by
    rw [hδ, hδ]
    exact key _ _ _ _
      ((δ_comp_σ_self_apply (n := 1) 1 e).trans (δ_comp_σ_succ_apply (n := 1) 0 e).symm)
      ((δ_comp_σ_succ_apply (n := 1) 0 e).trans (δ_comp_σ_self_apply (n := 1) 1 e).symm)
  have b₀ : X.δ 0 t₂ = SSet.yonedaEquiv (timeEnd 1 Δ[1] ≫ G) := by
    rw [hδ, hend]
    refine key _ _ _ _ ?_ (δ_comp_σ_self_apply (n := 1) 0 e)
    exact (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e).trans
      (congrArg _ stdSimplex_δ_zero_id)
  have hd := isCoCartesianEdge_long hp t₁ (a₂ ▸ h₀) (a₀ ▸ hc _)
  exact b₀ ▸ isCoCartesianEdge_second hp t₂ (b₂ ▸ hc _) (b₁ ▸ hd)

/-- Homotopy lifting from the end `1` over a simplex of the base: a homotopy given on a simplicial
subset with all the vertices extends as soon as its components at the last vertices of the new
simplices are coCartesian and lie over degenerate edges. -/
theorem exists_lift_homotopy_one_of_simplex {p : X ⟶ T} (hp : IsCoCartesianFibration p) {N : ℕ}
    (τ : Δ[N] ⟶ T) {B₀ : SSet.{u}} (A₀ : B₀.Subcomplex)
    (hA : ∀ b : B₀ _⦋0⦌, b ∈ A₀.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A₀ : SSet.{u}) ⟶ X) (w : B₀ ⟶ X)
    (v : Δ[1] ⊗ B₀ ⟶ Δ[N]) (hgw : timeEnd 1 (A₀ : SSet.{u}) ≫ g = A₀.ι ≫ w)
    (hgv : g ≫ p = Δ[1] ◁ A₀.ι ≫ v ≫ τ) (hwv : w ≫ p = timeEnd 1 B₀ ≫ v ≫ τ)
    (hedge : ∀ (n : ℕ) (b : B₀ _⦋n + 1⦌), b ∈ B₀.nonDegenerate (n + 1) →
      b ∉ A₀.obj (op ⦋n + 1⦌) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := (A₀ : SSet.{u}))
          ⟨B₀.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hA _⟩) ≫ g)) ∧
        ∃ s : (Δ[N] : SSet.{u}) _⦋0⦌, lift (𝟙 Δ[1]) (SSet.const
          (B₀.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)) ≫ v = SSet.const s) :
    ∃ l : Δ[1] ⊗ B₀ ⟶ X, Δ[1] ◁ A₀.ι ≫ l = g ∧ timeEnd 1 B₀ ≫ l = w ∧ l ≫ p = v ≫ τ := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} N
  let sq := IsPullback.of_hasPullback p τ
  have : InnerFibration (pullback.snd p τ) := innerFibration_of_isPullback sq hp.1
  have e₁ : g ≫ p = (Δ[1] ◁ A₀.ι ≫ v) ≫ τ := by rw [hgv, Category.assoc]
  have e₂ : w ≫ p = (timeEnd 1 B₀ ≫ v) ≫ τ := by rw [hwv, Category.assoc]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_one (p := pullback.snd p τ) A₀ hA
    (pullback.lift g _ e₁) (pullback.lift w _ e₂) v
    (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]; exact hgw)
      (by
        rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
        exact timeEnd_whiskerLeft_assoc 1 A₀.ι v))
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    (fun n b hb hbA => by
      obtain ⟨hc, s, hs⟩ := hedge n b hb hbA
      set k : (A₀ : SSet.{u}) _⦋0⦌ :=
        ⟨B₀.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hA _⟩ with hk
      have hc' : IsCoCartesianEdge (pullback.snd p τ)
          (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ pullback.lift g _ e₁)) :=
        IsCoCartesianEdge.of_isPullback sq (by
          rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
          exact hc)
      refine hc'.invStruct_of_degenerate (s := s) ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd, lift_whiskerLeft_assoc,
        SSet.const_comp]
      refine (congrArg SSet.yonedaEquiv hs).trans ?_
      change (Δ[N] : SSet.{u}).map _ s = (Δ[N] : SSet.{u}).map _ s
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _])
  refine ⟨l ≫ pullback.fst p τ, by rw [reassoc_of% hl₁, pullback.lift_fst],
    by rw [reassoc_of% hl₂, pullback.lift_fst], ?_⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hl₃]

/-- The contraction of `Δ[n]` to its last vertex. -/
noncomputable def lastContraction (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  mapOfPair ⟨fun x => if x.1 = 0 then x.2 else Fin.last n, fun x y h => by
    dsimp only
    by_cases hy : y.1 = 0
    · have hx : x.1 = 0 := le_antisymm (hy ▸ h.1) (Fin.zero_le _)
      rw [if_pos hx, if_pos hy]
      exact h.2
    · rw [if_neg hy]
      exact Fin.le_last _⟩

/-- The contraction starts at the identity. -/
@[reassoc]
theorem timeEnd_zero_lastContraction (n : ℕ) :
    timeEnd 0 Δ[n] ≫ lastContraction.{u} n = 𝟙 _ := by
  ext d x
  refine stdSimplex.ext _ _ fun j => ?_
  change ite ((0 : Fin 2) = 0) (stdSimplex.asOrderHom x j) (Fin.last n) = stdSimplex.asOrderHom x j
  exact if_pos rfl

/-- The contraction ends at the last vertex. -/
@[reassoc]
theorem timeEnd_one_lastContraction (n : ℕ) :
    timeEnd 1 Δ[n] ≫ lastContraction.{u} n =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext d x
  refine stdSimplex.ext _ _ fun j => ?_
  change ite ((1 : Fin 2) = 0) (stdSimplex.asOrderHom x j) (Fin.last n) = Fin.last n
  exact if_neg Fin.zero_ne_one.symm

/-- The contraction is stationary at the last vertex. -/
theorem lastContraction_last (n : ℕ) (k : (Δ[n] : SSet.{u}) _⦋0⦌) (hk : k 0 = Fin.last n) :
    lift (𝟙 Δ[1]) (SSet.const k) ≫ lastContraction.{u} n = SSet.const k := by
  ext d x
  refine stdSimplex.ext _ _ fun j => ?_
  change ite _ (k 0) (Fin.last n) = k 0
  rw [hk, ite_self]

/-- A new simplex of a simplex relative to its boundary ends at the last vertex. -/
theorem apply_last_of_notMem_boundary {n d : ℕ} (b : (Δ[n] : SSet.{u}) _⦋d⦌)
    (hb : b ∉ ∂Δ[n].obj (op ⦋d⦌)) : b (Fin.last d) = Fin.last n := by
  have hs : Function.Surjective fun j => b j := by
    by_contra h
    exact hb h
  obtain ⟨j, hj⟩ := hs (Fin.last n)
  exact le_antisymm (Fin.le_last _) (hj.symm.le.trans (stdSimplex.monotone_apply b (Fin.le_last j)))

section Lift

variable {E A B C : SSet.{u}} {p : E ⟶ A} {c : C ⟶ B} {i : A ⟶ B} {w : E ⟶ C}

/-- The weak lifting property over a constant simplex. -/
theorem exists_lift_verticalEquivalence_const (hc : IsCoCartesianFibration c)
    (hbij : ∀ (v : A _⦋0⦌) (n : ℕ) (s : Δ[n] ⟶ C), s ≫ c = SSet.const (i.app _ v) →
      ∃! x : Δ[n] ⟶ E, x ≫ p = SSet.const v ∧ x ≫ w = s)
    (n : ℕ) (v : A _⦋0⦌) (u : (∂Δ[n] : SSet.{u}) ⟶ E) (hu : u ≫ p = SSet.const v)
    (z : Δ[n] ⟶ C) (hz : z ≫ c = SSet.const (i.app _ v))
    (h : (∂Δ[n] : SSet.{u}) ⟶ VerticalEquivalence c) (hs : h ≫ source c = u ≫ w)
    (ht : h ≫ target c = ∂Δ[n].ι ≫ z) :
    ∃ (x : Δ[n] ⟶ E) (h' : Δ[n] ⟶ VerticalEquivalence c), ∂Δ[n].ι ≫ x = u ∧
      x ≫ p = SSet.const v ∧ ∂Δ[n].ι ≫ h' = h ∧ h' ≫ source c = x ≫ w ∧
        h' ≫ target c = z := by
  have := rlp_monomorphisms_target hc ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq h ∂Δ[n].ι (target c) z := ⟨ht⟩
  have hproj : (sq.lift ≫ source c) ≫ c = SSet.const (i.app _ v) := by
    rw [Category.assoc, source_comp, ← target_comp, reassoc_of% sq.fac_right, hz]
  obtain ⟨x, ⟨hxp, hxw⟩, -⟩ := hbij v n _ hproj
  refine ⟨x, sq.lift, ?_, hxp, sq.fac_left, hxw.symm, sq.fac_right⟩
  ext d y
  obtain ⟨d, rfl⟩ : ∃ k, d = op ⦋k⦌ := ⟨d.unop.len, rfl⟩
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv_symm_comp y (∂Δ[n].ι ≫ x)).symm.trans
    (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp y u))
  set y' := SSet.yonedaEquiv.symm y
  refine (hbij v d (y' ≫ ∂Δ[n].ι ≫ sq.lift ≫ source c) ?_).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · simp only [Category.assoc]
    rw [← Category.assoc sq.lift, hproj, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, hxp, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, hxw]
  · rw [Category.assoc, hu, SSet.comp_const]
  · rw [Category.assoc, ← hs, ← Category.assoc ∂Δ[n].ι, sq.fac_left]

/-- **Weak lifting along a map bijective on the fibres.** -/
theorem exists_lift_verticalEquivalence (hp : IsCoCartesianFibration p)
    (hc : IsCoCartesianFibration c) (hw : w ≫ c = p ≫ i)
    (hwc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge c (w.app _ e))
    (hbij : ∀ (v : A _⦋0⦌) (n : ℕ) (s : Δ[n] ⟶ C), s ≫ c = SSet.const (i.app _ v) →
      ∃! x : Δ[n] ⟶ E, x ≫ p = SSet.const v ∧ x ≫ w = s)
    (n : ℕ) (a : Δ[n] ⟶ A) (u : (∂Δ[n] : SSet.{u}) ⟶ E) (hu : u ≫ p = ∂Δ[n].ι ≫ a)
    (z : Δ[n] ⟶ C) (hz : z ≫ c = a ≫ i)
    (h : (∂Δ[n] : SSet.{u}) ⟶ VerticalEquivalence c) (hs : h ≫ source c = u ≫ w)
    (ht : h ≫ target c = ∂Δ[n].ι ≫ z) :
    ∃ (x : Δ[n] ⟶ E) (h' : Δ[n] ⟶ VerticalEquivalence c), ∂Δ[n].ι ≫ x = u ∧
      x ≫ p = a ∧ ∂Δ[n].ι ≫ h' = h ∧ h' ≫ source c = x ≫ w ∧ h' ≫ target c = z := by
  rcases n with _ | m
  · have ha : a = SSet.const (SSet.yonedaEquiv a) := by
      apply SSet.yonedaEquiv.injective
      change _ = A.map _ (SSet.yonedaEquiv a)
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
      exact (Functor.map_id_apply A _ _).symm
    rw [ha] at hu hz ⊢
    rw [SSet.comp_const] at hu
    rw [SSet.const_comp] at hz
    exact exists_lift_verticalEquivalence_const hc hbij 0 _ u hu z hz h hs ht
  have hcA : ∀ b : (Δ[m + 1] : SSet.{u}) _⦋0⦌, b ∈ ∂Δ[m + 1].obj (op ⦋0⦌) := fun b => by
    simp [boundary_obj_eq_univ]
  let H : Δ[1] ⊗ Δ[m + 1] ⟶ A := lastContraction (m + 1) ≫ a
  let v : A _⦋0⦌ := a.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)))
  have hH₀ : timeEnd 0 _ ≫ H = a := timeEnd_zero_lastContraction_assoc _ _
  have hH₁ : timeEnd 1 _ ≫ H = SSet.const v :=
    (timeEnd_one_lastContraction_assoc _ _).trans (SSet.const_comp _ _)
  -- transport of the boundary in the source
  obtain ⟨U, hUp, hU₀, hUc⟩ := hp.exists_transport_homotopy u (Δ[1] ◁ ∂Δ[m + 1].ι ≫ H) (by
    rw [timeEnd_whiskerLeft_assoc, hH₀, hu])
  -- transport of the paths on the boundary, relative to their start
  let j : (∂Δ[m + 1] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] := ι₀
  have : Mono j := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨Z₂, hZ₂, hZ₂j, hZ₂0, hZ₂c⟩ := hc.exists_transport_of_mono j ((h ▷ Δ[1]) ≫ ev c)
    (Δ[1] ◁ fst _ _ ≫ Δ[1] ◁ ∂Δ[m + 1].ι ≫ H ≫ i) (U ≫ w)
    (by
      rw [timeEnd_whiskerLeft_assoc, timeEnd_whiskerLeft_assoc, reassoc_of% hH₀, Category.assoc,
        ev_comp, whiskerRight_fst_assoc, ← target_comp, reassoc_of% ht, hz])
    (by
      rw [Category.assoc, hw, reassoc_of% hUp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ι₀_fst, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [reassoc_of% hU₀, ← hs, comp_source])
    (fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hwc _ (hUc k))
  -- transport of the target, relative to the boundary
  have hι₁ : timeEnd 0 _ ≫ Δ[1] ◁ (ι₁ : (∂Δ[m + 1] : SSet.{u}) ⟶ _) = ι₁ ≫ timeEnd 0 _ :=
    timeEnd_whiskerLeft _ _
  obtain ⟨Z, hZ, hZi, hZ0, hZc⟩ := hc.exists_transport_of_mono ∂Δ[m + 1].ι z (H ≫ i)
    (Δ[1] ◁ ι₁ ≫ Z₂)
    (by rw [reassoc_of% hH₀, hz])
    (by
      rw [Category.assoc, hZ₂, ← MonoidalCategory.whiskerLeft_comp_assoc, ι₁_fst,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [reassoc_of% hι₁, hZ₂0, ← comp_target, ht])
    (fun k => by
      rw [lift_whiskerLeft_assoc, SSet.const_comp]
      exact hZ₂c _)
  -- the problem in the fibre at the last vertex
  have hh₁ : (timeEnd 1 _ ≫ Z₂) ≫ c = fst _ _ ≫ SSet.const (i.app _ v) := by
    rw [Category.assoc, hZ₂, timeEnd_whiskerLeft_assoc, timeEnd_whiskerLeft_assoc,
      reassoc_of% hH₁, SSet.const_comp, SSet.comp_const]
  let h₁ : (∂Δ[m + 1] : SSet.{u}) ⟶ VerticalEquivalence c :=
    curry c (timeEnd 1 _ ≫ Z₂) hh₁ fun k => by
      let k' := lift (SSet.const (X := (Δ[1] : SSet.{u})) k) (𝟙 Δ[1])
      have := isCoCartesianEdge_timeEnd_one hc (Δ[1] ◁ k' ≫ Z₂)
        (fun s => by rw [lift_whiskerLeft_assoc, SSet.const_comp]; exact hZ₂c _)
        (by
          rw [timeEnd_whiskerLeft_assoc, hZ₂0]
          exact isCoCartesianEdge_component c h k)
      rwa [timeEnd_whiskerLeft_assoc] at this
  obtain ⟨x₁, h₁', hx₁u, hx₁p, hh₁', hh₁s, hh₁t⟩ :=
    exists_lift_verticalEquivalence_const hc hbij (m + 1) v (timeEnd 1 _ ≫ U)
      (by rw [Category.assoc, hUp, timeEnd_whiskerLeft_assoc, hH₁, SSet.comp_const])
      (timeEnd 1 _ ≫ Z) (by rw [Category.assoc, hZ, reassoc_of% hH₁, SSet.const_comp])
      h₁
      (by
        rw [comp_source, whiskerRight_curry_ev, ← timeEnd_whiskerLeft_assoc, hZ₂j,
          Category.assoc])
      (by
        rw [comp_target, whiskerRight_curry_ev, ← timeEnd_whiskerLeft_assoc, ← hZi,
          timeEnd_whiskerLeft_assoc])
  -- back in the source
  obtain ⟨X', hX'U, hX'1, hX'p⟩ := exists_lift_homotopy_one_of_simplex hp a ∂Δ[m + 1] hcA U x₁
    (lastContraction (m + 1)) hx₁u.symm hUp (by rw [hx₁p, ← hH₁]) fun d b hb hbA =>
      ⟨hUc _, _, lastContraction_last _ _ (apply_last_of_notMem_boundary b hbA)⟩
  -- back for the paths, relative to the boundary and to both ends
  have sqM : IsPushout (Δ[1] ◁ (∂Δ[m + 1].ι ▷ (∂Δ[1] : SSet.{u})))
      (Δ[1] ◁ ((∂Δ[m + 1] : SSet.{u}) ◁ ∂Δ[1].ι)) (Δ[1] ◁ Subcomplex.unionProd.ι₁ _ _)
      (Δ[1] ◁ Subcomplex.unionProd.ι₂ _ _) :=
    (Subcomplex.unionProd.isPushout ∂Δ[m + 1] ∂Δ[1]).map (tensorLeft (Δ[1] : SSet.{u}))
  let ends : Δ[1] ⊗ (Δ[m + 1] ⊗ (∂Δ[1] : SSet.{u})) ⟶ C :=
    (α_ _ _ _).inv ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Eventual.endsDesc (Z := Δ[0]) (fst _ _ ≫ X' ≫ w) (fst _ _ ≫ Z)
  have hends : ∀ ε, Δ[1] ◁ Eventual.endIncl Δ[m + 1] ε ≫ ends =
      (![X' ≫ w, Z] : Fin 2 → (Δ[1] ⊗ Δ[m + 1] ⟶ C)) ε := fun ε => by
    have e : Δ[1] ◁ Eventual.endIncl (Δ[m + 1] : SSet.{u}) ε ≫ (α_ _ _ _).inv ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
          Eventual.endIncl (Δ[1] ⊗ Δ[m + 1]) ε ▷ Δ[0] := rfl
    simp only [ends]
    rw [reassoc_of% e]
    fin_cases ε
    · exact (congrArg (_ ≫ ·) (Eventual.endIncl_zero_endsDesc _ _)).trans (lift_fst_assoc _ _ _)
    · exact (congrArg (_ ≫ ·) (Eventual.endIncl_one_endsDesc _ _)).trans (lift_fst_assoc _ _ _)
  let G₀ : Δ[1] ⊗ (Subcomplex.unionProd.{u} ∂Δ[m + 1] ∂Δ[1] : SSet.{u}) ⟶ C := sqM.desc ends Z₂ (by
    apply (cancel_epi (α_ _ _ _).hom).1
    apply Eventual.ends_hom_ext'
    intro ε
    have e : Eventual.endIncl (Δ[1] ⊗ (∂Δ[m + 1] : SSet.{u})) ε ≫ (α_ _ _ _).hom =
        Δ[1] ◁ Eventual.endIncl (∂Δ[m + 1] : SSet.{u}) ε := rfl
    rw [reassoc_of% e, reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    have e' : Eventual.endIncl (∂Δ[m + 1] : SSet.{u}) ε ≫ ∂Δ[m + 1].ι ▷ (∂Δ[1] : SSet.{u}) =
        ∂Δ[m + 1].ι ≫ Eventual.endIncl Δ[m + 1] ε := rfl
    rw [e', MonoidalCategory.whiskerLeft_comp_assoc, hends]
    revert ε
    refine Fin.forall_fin_two.2 ⟨fun _ _ => ?_, fun _ _ => ?_⟩
    · change _ = Δ[1] ◁ (Eventual.endIncl _ 0 ≫ _) ≫ _
      rw [(Eventual.endIncl_whiskerLeft _).1, Matrix.cons_val_zero, reassoc_of% hX'U, hZ₂j]
    · change _ = Δ[1] ◁ (Eventual.endIncl _ 1 ≫ _) ≫ _
      rw [(Eventual.endIncl_whiskerLeft _).2, Matrix.cons_val_one, Matrix.cons_val_zero, hZi])
  have hG₀₁ : Δ[1] ◁ Subcomplex.unionProd.ι₂ _ _ ≫ G₀ = Z₂ := sqM.inr_desc _ _ _
  have hG₀₂ : Δ[1] ◁ Subcomplex.unionProd.ι₁ _ _ ≫ G₀ = ends := sqM.inl_desc _ _ _
  have hends_hom : ∀ {Y : SSet.{u}} {f g : Δ[1] ⊗ (Δ[m + 1] ⊗ (∂Δ[1] : SSet.{u})) ⟶ Y},
      (∀ ε, Δ[1] ◁ Eventual.endIncl Δ[m + 1] ε ≫ f = Δ[1] ◁ Eventual.endIncl Δ[m + 1] ε ≫ g) →
        f = g := fun {Y f g} hfg => by
    apply (cancel_epi (α_ _ _ _).hom).1
    apply Eventual.ends_hom_ext'
    intro ε
    exact hfg ε
  have hMA : ∀ b : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ (Subcomplex.unionProd.{u} ∂Δ[m + 1] ∂Δ[1]).obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hcA b.1))
  obtain ⟨G, hGM, hG1, hGc⟩ := exists_lift_homotopy_one_of_simplex hc (a ≫ i) (Subcomplex.unionProd.{u} ∂Δ[m + 1] ∂Δ[1]) hMA G₀
    ((h₁' ▷ Δ[1]) ≫ ev c) (Δ[1] ◁ fst _ _ ≫ lastContraction (m + 1))
    (by
      apply (Subcomplex.unionProd.isPushout ∂Δ[m + 1] ∂Δ[1]).hom_ext
      · rw [← timeEnd_whiskerLeft_assoc, hG₀₂, Subcomplex.unionProd.ι₁_ι_assoc]
        apply Eventual.ends_hom_ext'
        intro ε
        rw [← timeEnd_whiskerLeft_assoc, hends]
        revert ε
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [← Category.assoc _ (_ ◁ _), (Eventual.endIncl_whiskerLeft _).1, Matrix.cons_val_zero,
            reassoc_of% hX'1, ← comp_source, hh₁s]
        · rw [← Category.assoc _ (_ ◁ _), (Eventual.endIncl_whiskerLeft _).2, Matrix.cons_val_one,
            Matrix.cons_val_zero, ← comp_target, hh₁t]
      · rw [← timeEnd_whiskerLeft_assoc, hG₀₁, Subcomplex.unionProd.ι₂_ι_assoc,
          ← comp_whiskerRight_assoc, hh₁', whiskerRight_curry_ev])
    (by
      apply sqM.hom_ext
      · rw [← Category.assoc, hG₀₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Subcomplex.unionProd.ι₁_ι]
        refine hends_hom fun ε => ?_
        rw [← Category.assoc, hends, ← MonoidalCategory.whiskerLeft_comp_assoc]
        revert ε
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [(Eventual.endIncl_whiskerLeft _).1, Matrix.cons_val_zero]
          simp only [Category.assoc]
          rw [hw, reassoc_of% hX'p, ← MonoidalCategory.whiskerLeft_comp_assoc, ι₀_fst,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
        · rw [(Eventual.endIncl_whiskerLeft _).2, Matrix.cons_val_one, Matrix.cons_val_zero]
          simp only [Category.assoc]
          rw [hZ, ← MonoidalCategory.whiskerLeft_comp_assoc, ι₁_fst,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
          exact Category.assoc _ _ _
      · rw [← Category.assoc, hG₀₁, hZ₂]
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.unionProd.ι₂_ι,
          whiskerRight_fst]
        rfl)
    (by
      rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, ← source_comp, reassoc_of% hh₁s, hw,
        reassoc_of% hx₁p, SSet.const_comp, SSet.comp_const]
      simp only [Category.assoc]
      rw [timeEnd_whiskerLeft_assoc, timeEnd_one_lastContraction_assoc, SSet.const_comp,
        SSet.comp_const]
      rfl)
    fun d b hb hbM => by
      replace hbM := not_or.1 (mt (Subcomplex.mem_unionProd_iff _ _ _).2 hbM)
      refine ⟨?_, stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)), ?_⟩
      · set k := (Δ[m + 1] ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last _)).op b
        have e : (⟨k, hMA k⟩ : (Subcomplex.unionProd.{u} ∂Δ[m + 1] ∂Δ[1] : SSet.{u}) _⦋0⦌) =
            (Subcomplex.unionProd.ι₂ ∂Δ[m + 1] ∂Δ[1]).app _ (⟨k.1, hcA _⟩, k.2) := Subtype.ext rfl
        rw [e]
        have := hZ₂c (⟨k.1, hcA _⟩, k.2)
        rw [← hG₀₁, lift_whiskerLeft_assoc] at this
        exact this
      · rw [lift_whiskerLeft_assoc, SSet.const_comp]
        refine (lastContraction_last _ _ (apply_last_of_notMem_boundary b.1 hbM.2)).trans ?_
        refine congrArg SSet.const (stdSimplex.ext _ _ fun l => ?_)
        exact apply_last_of_notMem_boundary b.1 hbM.2
  -- the two sides at the start
  have hh' : (timeEnd 0 _ ≫ G) ≫ c = fst _ _ ≫ a ≫ i := by
    rw [Category.assoc, hGc]
    simp only [Category.assoc]
    rw [timeEnd_whiskerLeft_assoc, timeEnd_zero_lastContraction_assoc]
  have hrest : ∂Δ[m + 1].ι ▷ Δ[1] ≫ timeEnd 0 _ ≫ G = (h ▷ Δ[1]) ≫ ev c := by
    rw [← timeEnd_whiskerLeft_assoc, ← hZ₂0, ← hG₀₁, ← hGM,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.unionProd.ι₂_ι]
  let h' : Δ[m + 1] ⟶ VerticalEquivalence c := curry c (timeEnd 0 _ ≫ G) hh' fun k => by
    have hk : lift (SSet.const k) (𝟙 Δ[1]) =
        lift (SSet.const (⟨k, hcA k⟩ : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫
          ∂Δ[m + 1].ι ▷ Δ[1] := by
      rw [lift_whiskerRight]
      rfl
    rw [hk, Category.assoc, hrest]
    exact isCoCartesianEdge_component c h _
  have hGend : ∀ ε, Δ[1] ◁ Eventual.endIncl Δ[m + 1] ε ≫ Δ[1] ◁ (Δ[m + 1] ◁ ∂Δ[1].ι) ≫ G =
      (![X' ≫ w, Z] : Fin 2 → (Δ[1] ⊗ Δ[m + 1] ⟶ C)) ε := fun ε => by
    rw [← hends, ← hG₀₂, ← hGM, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc, Subcomplex.unionProd.ι₁_ι]
  have hend : (ι₀ : Δ[m + 1] ⟶ Δ[m + 1] ⊗ Δ[1]) ≫ timeEnd 0 _ ≫ G = timeEnd 0 _ ≫ X' ≫ w ∧
      (ι₁ : Δ[m + 1] ⟶ Δ[m + 1] ⊗ Δ[1]) ≫ timeEnd 0 _ ≫ G = timeEnd 0 _ ≫ Z := by
    constructor
    · have := timeEnd 0 _ ≫= hGend 0
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, (Eventual.endIncl_whiskerLeft _).1,
        timeEnd_whiskerLeft_assoc, Matrix.cons_val_zero] at this
      exact this
    · have := timeEnd 0 _ ≫= hGend 1
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, (Eventual.endIncl_whiskerLeft _).2,
        timeEnd_whiskerLeft_assoc, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      exact this
  refine ⟨timeEnd 0 _ ≫ X', h', ?_, by rw [Category.assoc, hX'p, hH₀], ?_, ?_, ?_⟩
  · rw [← timeEnd_whiskerLeft_assoc, hX'U, hU₀]
  · apply VerticalEquivalence.hom_ext c
    rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hrest]
  · rw [comp_source, whiskerRight_curry_ev, hend.1, Category.assoc]
  · rw [comp_target, whiskerRight_curry_ev, hend.2, hZ0]

end Lift

end InfinityCat.Straightening
