import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsIntoSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBase
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.Stable.InitialTransfer
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# The fibre over an initial object is coreflective

Let `p : X ⟶ S` and `q : X ⟶ T` make an inner fibration to the product and let `s₀` be strongly
initial in `S`.  A Cartesian edge from the fibre over `s₀` whose image in `T` is invertible is
strongly final among the arrows from the fibre to its target; so if every object receives one,
the fibre over `s₀` is coreflective, by a coreflection strictly over `T`.

## Main results

* `LanglandsSpectral.isStronglyFinal_pointOfEdge_fibre`: the criterion.
* `LanglandsSpectral.exists_cartesian_coreflection`: a coreflection with prescribed Cartesian
  arrows, strictly over the other base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {X S T : SSet.{u}} [Quasicategory T] {p : X ⟶ S} {q : X ⟶ T}
  [InnerFibration (lift p q)] {s₀ : S _⦋0⦌}

/-- A Cartesian edge from the fibre over a strongly initial object, invertible in the other
base, is strongly final among the arrows from the fibre to its target. -/
theorem isStronglyFinal_pointOfEdge_fibre (hs₀ : IsStronglyInitial s₀)
    {x : X _⦋0⦌} {a : (fibre p s₀ : SSet.{u}) _⦋0⦌} (ε : Edge ((fibre p s₀).ι.app _ a) x)
    (hε : SSet.IsCartesianEdge (lift p q) ε.edge) (hq : IsInvertibleEdge (ε.map q)) :
    IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
  intro n σ hσ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    simp [A, boundary_obj_eq_univ]
  let last : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    SSet.const (boundaryVertex n (Fin.last (n + 1)))
  have hlast : last ≫ σ = overObjects.pointOfEdge ε := by
    refine SSet.yonedaEquiv.injective ?_
    rw [const_comp, SSet.yonedaEquiv_const]
    exact hσ
  let H : (A : SSet.{u}) ⊗ Δ[1] ⟶ X := overObjects.homotopy σ
  have H₀ : ι₀ ≫ H ≫ p = SSet.const s₀ := by
    rw [← Category.assoc, overObjects.ι₀_homotopy, Category.assoc, Category.assoc, fibre_ι_comp,
      comp_const, comp_const]
  have H₁ : ∀ {Y : SSet.{u}} (r : X ⟶ Y), ι₁ ≫ H ≫ r = SSet.const (r.app _ x) := fun r => by
    rw [← Category.assoc, overObjects.ι₁_homotopy, const_comp]
  -- the value at the last vertex is the edge
  have htr : ∀ b : (A : SSet.{u}) _⦋0⦌, b = boundaryVertex n (Fin.last (n + 1)) →
      homotopyTrace H b = ε.edge := by
    rintro _ rfl
    have h := congrArg (fun φ => lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy φ) hlast
    rw [overObjects.homotopy_comp, overObjects.homotopy_pointOfEdge, lift_snd_assoc,
      Category.id_comp, lift_whiskerRight_assoc, const_comp] at h
    rw [homotopyTrace]
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (Equiv.apply_symm_apply _ ε.edge)
    rw [← h]
    rfl
  have hb : ∀ (m : ℕ) (b : (Δ[n + 1] : SSet.{u}) _⦋m + 1⦌), b ∉ A.obj (op ⦋m + 1⦌) →
      (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b,
        hA _⟩ : (A : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) := fun m b hb => by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
    show stdSimplex.asOrderHom b (Fin.last (m + 1)) = Fin.last (n + 1)
    rw [mem_boundary_iff_notMem_range] at hb
    obtain ⟨l, hl⟩ : Fin.last (n + 1) ∈ Set.range (stdSimplex.asOrderHom b) := by
      by_contra h
      exact hb ⟨_, h⟩
    exact le_antisymm (Fin.le_last _) (hl ▸ (stdSimplex.asOrderHom b).monotone (Fin.le_last l))
  -- the cylinder in the two bases
  let pt : S ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from S
  have hinit : IsInitialOver pt s₀ := fun m τ _ _ hτ =>
    (hs₀ m τ hτ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨P, hP, hP₀, hP₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := pt) A (H ≫ p)
    (g₀ := SSet.const s₀) (g₁ := SSet.const (p.app _ x))
    (by rw [H₀, comp_const]) (by rw [H₁, comp_const])
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ => by rwa [SSet.const_app_vertex]
  obtain ⟨Q, hQ, hQ₁⟩ := exists_cylinder_one A hA (H ≫ q) (SSet.const (q.app _ x))
    (by rw [H₁, comp_const]) fun m b hb' => by
      obtain ⟨I⟩ := hq.nonempty_invStruct
      refine ⟨I.ofEq (Eq.symm ?_)⟩
      show homotopyTrace (H ≫ q) _ = q.app _ ε.edge
      rw [hb m b hb', homotopyTrace, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg (q.app _) (htr _ rfl)
  -- the lift
  let swap : ∀ Y : SSet.{u}, Δ[1] ⊗ Y ⟶ Y ⊗ Δ[1] := fun Y => lift (snd _ _) (fst _ _)
  have hswap : ∀ {Y : SSet.{u}} (j : Fin 2), lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Y) ≫
      swap Y = lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hnat : Δ[1] ◁ A.ι ≫ swap _ = swap _ ≫ A.ι ▷ Δ[1] := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hV : H ≫ lift p q = A.ι ▷ Δ[1] ≫ lift P Q := by
    rw [comp_lift, comp_lift, hP, hQ]
  obtain ⟨l, hl, hl₁, hlV⟩ := exists_lift_homotopy_one_of_isCartesianEdge (p := lift p q) A hA
    (swap _ ≫ H) (SSet.const x) (swap _ ≫ lift P Q)
    (by
      rw [← Category.assoc, hswap 1, comp_const]
      exact overObjects.ι₁_homotopy σ)
    (by rw [Category.assoc, hV, ← reassoc_of% hnat])
    (by
      rw [← Category.assoc, hswap 1, const_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, show lift (𝟙 (Δ[n + 1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ P = SSet.const (p.app _ x) from hP₁,
          const_comp]
        rfl
      · rw [Category.assoc, lift_snd, show lift (𝟙 (Δ[n + 1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Q = SSet.const (q.app _ x) from hQ₁,
          const_comp]
        rfl)
    fun m b _ hb' => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst, hb m b hb',
        ← homotopyTrace, htr _ rfl]
      exact hε
  -- the filler
  let swap' : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[n + 1] := lift (snd _ _) (fst _ _)
  have hswap' : swap' ≫ swap _ = 𝟙 _ := by simp [swap, swap', comp_lift]
  have hlP : swap' ≫ l ≫ p = P := by
    have h := congrArg (swap' ≫ · ≫ fst S T) hlV
    simpa [reassoc_of% hswap'] using h
  have hrange : Subcomplex.range (ι₀ ≫ swap' ≫ l) ≤ fibre p s₀ :=
    range_le_fibre _ _ _ (by rw [Category.assoc, Category.assoc, hlP, hP₀])
  refine ⟨overObjects.mk (Subcomplex.lift _ hrange) (swap' ≫ l)
    (Subcomplex.lift_ι _ _).symm ?_, ?_⟩
  · rw [← Category.assoc, show (ι₁ : (Δ[n + 1] : SSet.{u}) ⟶ _) ≫ swap' =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap', ι₁]]
    exact hl₁
  have hH : A.ι ▷ Δ[1] ≫ swap' ≫ l = H := by
    have e : A.ι ▷ Δ[1] ≫ swap' = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ A.ι := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
    rw [reassoc_of% e, hl, ← Category.assoc, show lift (snd (A : SSet.{u}) Δ[1]) (fst _ _) ≫
      swap _ = 𝟙 _ by simp [swap, comp_lift], Category.id_comp]
  refine overObjects.hom_ext ((cancel_mono (fibre p s₀).ι).1 ?_) ?_
  · rw [Category.assoc ∂Δ[n + 1].ι, overObjects.mk_base, Category.assoc, Subcomplex.lift_ι,
      ← overObjects.ι₀_homotopy σ, ← ι₀_comp_assoc]
    exact congrArg (ι₀ ≫ ·) hH
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
    exact hH

/-- Cylinders on the simplicial subset of the vertices agree if their components do. -/
theorem vertexSubcomplex_cylinder_ext {K Y : SSet.{u}}
    {f g : (vertexSubcomplex K : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (h : ∀ x, homotopyTrace f ⟨x, mem_vertexSubcomplex x⟩ =
      homotopyTrace g ⟨x, mem_vertexSubcomplex x⟩) : f = g := by
  let c : ((vertexSubcomplex K : SSet.{u}) ⊗ Δ[1] ⟶ Y) →
      ((vertexSubcomplex K : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) := fun f =>
    MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ f)
  have hc : ∀ f, lift (snd (vertexSubcomplex K : SSet.{u}) Δ[1]) (fst _ _) ≫
      MonoidalClosed.uncurry (c f) = f := fun f => by
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst,
      lift_fst_snd, Category.id_comp]
  suffices hfg : c f = c g by rw [← hc f, ← hc g, hfg]
  refine vertexSubcomplex_hom_ext fun x => (homVertexEquiv _ Y).symm.injective ?_
  refine (component_swap_uncurry _ _).symm.trans (Eq.trans ?_ (component_swap_uncurry _ _))
  rw [hc, hc]
  exact SSet.yonedaEquiv.injective (h x)

omit [Quasicategory T] in
/-- Cartesian edges from the fibre over a strongly initial object, over identities of the other
base, are the components of a transformation over that base to the identity from a map into the
fibre. -/
theorem exists_cartesian_coreflection (hs₀ : IsStronglyInitial s₀) (P : X _⦋1⦌ → Prop)
    (h : ∀ x : X _⦋0⦌, ∃ e : X _⦋1⦌, p.app _ (X.δ 1 e) = s₀ ∧ X.δ 0 e = x ∧
      q.app _ e = T.σ 0 (q.app _ x) ∧ SSet.IsCartesianEdge (lift p q) e ∧ P e) :
    ∃ (G : X ⟶ (fibre p s₀ : SSet.{u})) (H : X ⊗ Δ[1] ⟶ X),
      ι₀ ≫ H = G ≫ (fibre p s₀).ι ∧ ι₁ ≫ H = 𝟙 X ∧ H ≫ q = fst _ _ ≫ q ∧
        ∀ x, SSet.IsCartesianEdge (lift p q) (homotopyTrace H x) ∧ P (homotopyTrace H x) := by
  choose e he₀ he₁ heq hec heP using h
  let A := vertexSubcomplex X
  obtain ⟨g, hg⟩ := exists_homotopy_vertexSubcomplex fun x => SSet.yonedaEquiv.symm (e x)
  have htr : ∀ x, homotopyTrace g ⟨x, mem_vertexSubcomplex x⟩ = e x := fun x => by
    unfold homotopyTrace
    rw [hg, Equiv.apply_symm_apply]
  have hend : ∀ (i : Fin 2) (x : X _⦋0⦌),
      (lift (𝟙 (A : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ g).app _
        ⟨x, mem_vertexSubcomplex x⟩ = X.δ i.rev (e x) := fun i x => by
    refine Eq.trans ?_ (overObjects.yonedaEquiv_symm_app_rev (e x) i.rev)
    rw [← hg x]
    refine congrArg (g.app _) (Prod.ext ?_ ?_)
    · refine (SSet.const_app_vertex (Y := (A : SSet.{u})) (Z := (Δ[1] : SSet.{u})) ?_ ?_).symm
    · exact SSet.stdSimplex.ext _ _ fun _ => (Fin.rev_rev i).symm
  have hg₁ : ι₁ ≫ g = A.ι := vertexSubcomplex_hom_ext fun x =>
    (hend 1 x).trans (he₁ x)
  have hg₀ : ι₀ ≫ g ≫ p = SSet.const s₀ := vertexSubcomplex_hom_ext fun x =>
    ((congrArg (p.app _) (hend 0 x)).trans (he₀ x)).trans (SSet.const_app_vertex _ _).symm
  have hgq : g ≫ q = fst _ _ ≫ A.ι ≫ q := vertexSubcomplex_cylinder_ext fun x => by
    unfold homotopyTrace
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine ((congrArg (q.app _) (htr x)).trans (heq x)).trans ?_
    rw [lift_fst_assoc]
    exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => T.map φ.op (q.app _ x))
      (Subsingleton.elim _ _) |>.trans (NatTrans.naturality_apply q _ _).symm
  let pt : S ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from S
  have hinit : IsInitialOver pt s₀ := fun m τ _ _ hτ =>
    (hs₀ m τ hτ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨P', hP', hP₀, hP₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := pt) A (g ≫ p)
    (g₀ := SSet.const s₀) (g₁ := p)
    (by rw [hg₀, comp_const]) (by rw [← Category.assoc, hg₁])
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ => by rwa [SSet.const_app_vertex]
  let swap : ∀ Y : SSet.{u}, Δ[1] ⊗ Y ⟶ Y ⊗ Δ[1] := fun Y => lift (snd _ _) (fst _ _)
  have hswap : ∀ {Y : SSet.{u}} (j : Fin 2), lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Y) ≫
      swap Y = lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hnat : Δ[1] ◁ A.ι ≫ swap _ = swap _ ≫ A.ι ▷ Δ[1] := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  obtain ⟨l, hl, hl₁, hlV⟩ := exists_lift_homotopy_one_of_isCartesianEdge (p := lift p q) A
    mem_vertexSubcomplex (swap _ ≫ g) (𝟙 X) (swap _ ≫ lift P' (fst _ _ ≫ q))
    (by rw [← Category.assoc, hswap 1, Category.comp_id]; exact hg₁)
    (by rw [Category.assoc, reassoc_of% hnat,
      show g ≫ lift p q = A.ι ▷ Δ[1] ≫ lift P' (fst _ _ ≫ q) by
      rw [comp_lift, comp_lift, hP', hgq, whiskerRight_fst_assoc]])
    (by
      rw [← Category.assoc, hswap 1, Category.id_comp]
      exact (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, lift_fst]; exact hP₁)
        (by rw [Category.assoc, lift_snd, lift_snd]; exact ι₁_fst_assoc _ q)).symm)
    fun m b _ _ => by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact (congrArg (SSet.IsCartesianEdge (lift p q)) (htr _)).mpr (hec _)
  let swap' : X ⊗ Δ[1] ⟶ Δ[1] ⊗ X := lift (snd _ _) (fst _ _)
  have hswap' : swap' ≫ swap X = 𝟙 _ := by simp [swap, swap', comp_lift]
  have hH₁ : ι₁ ≫ swap' ≫ l = 𝟙 X := by
    rw [← Category.assoc, show ι₁ ≫ swap' = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap', ι₁]]
    exact hl₁
  have hlpq : (swap' ≫ l) ≫ lift p q = lift P' (fst _ _ ≫ q) := by
    rw [Category.assoc, hlV, reassoc_of% hswap']
  have hHp : swap' ≫ l ≫ p = P' := by
    simpa using congrArg (· ≫ fst S T) hlpq
  have hHq : (swap' ≫ l) ≫ q = fst _ _ ≫ q := by
    simpa using congrArg (· ≫ snd S T) hlpq
  have hHA : A.ι ▷ Δ[1] ≫ swap' ≫ l = g := by
    have e : A.ι ▷ Δ[1] ≫ swap' = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ A.ι := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
    rw [reassoc_of% e, hl, ← Category.assoc, show lift (snd (A : SSet.{u}) Δ[1]) (fst _ _) ≫
      swap _ = 𝟙 _ by simp [swap, comp_lift], Category.id_comp]
  have hrange : Subcomplex.range (ι₀ ≫ swap' ≫ l) ≤ fibre p s₀ :=
    range_le_fibre _ _ _ (by rw [Category.assoc, Category.assoc, hHp, hP₀])
  refine ⟨Subcomplex.lift _ hrange, swap' ≫ l, (Subcomplex.lift_ι _ _).symm, hH₁, hHq, fun x => ?_⟩
  have hx : homotopyTrace (swap' ≫ l) x = e x := by
    rw [← htr x, ← hHA]
    exact (homotopyTrace_whiskerRight A.ι (swap' ≫ l) ⟨x, mem_vertexSubcomplex x⟩).symm
  rw [hx]
  exact ⟨hec x, heP x⟩

end LanglandsSpectral
