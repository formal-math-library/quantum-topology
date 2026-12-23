import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Comma
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Square
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Fibrewise universal arrows are relatively initial

Let `G : D ⟶ C` be a map over `S`. Suppose that cylinders lift to `C` and `D` from their ends
`1`, relative to monomorphisms, with components in classes of edges `𝒞` and `𝒟` which contain
the degenerate edges and which `G` respects; this holds for the classes of Cartesian edges of
two Cartesian fibrations if `G` preserves Cartesian edges. Then an arrow `c ⟶ G d` over a vertex
`s` which is universal within the fibre over `s` is initial in the relative comma object over
`C` (Lurie, *Higher algebra*, Proposition 7.3.2.6): a boundary is moved into the fibre over `s`
along the contraction of the simplex to its vertex `0`, filled there, and moved back.

## Main definitions and results

* `InfinityCat.relComma.IsFibrewiseUniversal`: universality within the fibre.
* `InfinityCat.relComma.isInitialOver_src`: universality within the fibre implies initiality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {C D S T X K : SSet.{u}}

/-- The edge of a cylinder followed by a map. -/
theorem cylinderEdge_comp (g : Δ[1] ⊗ K ⟶ X) (F : X ⟶ C) (k : K _⦋0⦌) :
    cylinderEdge (g ≫ F) k = F.app _ (cylinderEdge g k) := by
  rw [cylinderEdge, cylinderEdge, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- The edge of a constant cylinder is degenerate. -/
theorem cylinderEdge_snd (f : K ⟶ X) (k : K _⦋0⦌) :
    cylinderEdge (snd _ _ ≫ f) k = X.σ 0 (f.app _ k) := by
  rw [cylinderEdge, lift_snd_assoc, const_comp]
  exact yonedaEquiv_const_one _

/-- A degenerate edge of an inner fibration over a quasicategory is coCartesian. -/
theorem isCoCartesianEdge_σ_zero' [Quasicategory S] {p : X ⟶ S} (hp : InnerFibration p)
    (x : X _⦋0⦌) : IsCoCartesianEdge p (X.σ 0 x) :=
  fun n σ₀ τ w hd => by
    have := hp
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(Edge.InvStruct.invStructId x).ofEq hd.symm⟩

/-- The contraction of a simplex to its vertex `0`. -/
def contraction (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l => if stdSimplex.asOrderHom z.1 l = 0 then 0 else stdSimplex.asOrderHom z.2 l,
      fun a b h => by
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hb ▸ (stdSimplex.asOrderHom z.1).monotone h)
            (Fin.zero_le _)) ha
        · exact (stdSimplex.asOrderHom z.2).monotone h⟩)
  naturality _ _ _ := rfl

/-- Two simplices of a standard simplex with the same vertices are equal. -/
theorem asOrderHom_injective {n : ℕ} {d : SimplexCategoryᵒᵖ} {x y : (Δ[n] : SSet.{u}).obj d}
    (h : ∀ l, stdSimplex.asOrderHom x l = stdSimplex.asOrderHom y l) : x = y :=
  ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The contraction ends at the identity. -/
theorem endIncl_one_contraction (n : ℕ) :
    endIncl 1 Δ[n] ≫ contraction.{u} n = 𝟙 _ := by
  ext d z
  refine asOrderHom_injective fun l => ?_
  change (if (1 : Fin 2) = 0 then (0 : Fin (n + 1)) else _) = _
  rw [if_neg (by decide)]
  rfl

/-- The contraction starts at the vertex `0`. -/
theorem endIncl_zero_contraction (n : ℕ) :
    endIncl 0 Δ[n] ≫ contraction.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d z
  refine asOrderHom_injective fun l => ?_
  change (if (0 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom z l) = _
  rw [if_pos rfl]
  rfl

/-- The contraction fixes the vertex `0`. -/
theorem whiskerLeft_const_contraction (n : ℕ) :
    (Δ[1] : SSet.{u}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[n]) ≫
        contraction n = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d z
  refine asOrderHom_injective fun l => ?_
  change (if stdSimplex.asOrderHom z.1 l = 0 then (0 : Fin (n + 1)) else 0) = 0
  exact ite_self _

/-- The vertex `0` of a boundary, as a map from the point. -/
abbrev boundaryZero (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  SSet.const (boundaryVertex n 0)

/-- A map from the point is a monomorphism. -/
instance mono_of_point (f : (Δ[0] : SSet.{u}) ⟶ X) : Mono f :=
  stdSimplex.isTerminalObj₀.mono_from f

/-- A vertex outside which a nondegenerate simplex has no first vertex: the first vertex of a
simplex outside `Δ[1] ⊗ ∂Δ[n + 1]` lies over the vertex `0`. -/
theorem map_const_zero_eq {n m : ℕ} (b : (Δ[n + 1] : SSet.{u}) _⦋m + 1⦌)
    (hb : b ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋m + 1⦌)) :
    (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
      (boundaryVertex.{u} n 0).1 := by
  have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
    by_contra h
    exact hb h
  obtain ⟨l, hl⟩ := hs 0
  refine asOrderHom_injective fun i => ?_
  refine le_antisymm ?_ (Fin.zero_le _)
  exact ((stdSimplex.asOrderHom b).monotone (Fin.zero_le l)).trans hl.le

namespace relComma

variable {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

/-- The vertex `m` of the comma object is universal within its fibre: every boundary starting
at it fills over every simplex of `C` in that fibre. -/
def IsFibrewiseUniversal (m : (relComma q p G) _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ relComma q p G) (τ : Δ[n + 1] ⟶ C),
    σ ≫ src q p G = ∂Δ[n + 1].ι ≫ τ → σ.app _ (boundaryVertex n 0) = m →
      τ ≫ q = SSet.const (q.app _ ((src q p G).app _ m)) →
        ∃ l : Δ[n + 1] ⟶ relComma q p G, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ src q p G = τ

/-- Universality within the fibre implies initiality over the source. -/
theorem isInitialOver_src [Quasicategory S] [InnerFibration q] [InnerFibration p]
    (hG : G ≫ q = p) {𝒞 : C _⦋1⦌ → Prop} {𝒟 : D _⦋1⦌ → Prop}
    (hC : HasRelativeTransport q 𝒞) (hD : HasRelativeTransport p 𝒟)
    (hC₀ : ∀ x, 𝒞 (C.σ 0 x)) (hD₀ : ∀ x, 𝒟 (D.σ 0 x))
    (hG₁ : ∀ e, 𝒟 e → 𝒞 (G.app _ e))
    {m : (relComma q p G) _⦋0⦌} (hm : IsFibrewiseUniversal m) :
    IsInitialOver (src q p G) m := by
  intro n σ τ hσ hσm
  let i₀ : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := boundaryZero n
  let mp : (Δ[0] : SSet.{u}) ⟶ relComma q p G := i₀ ≫ σ
  have hmp : mp = SSet.const m := by rw [show mp = i₀ ≫ σ from rfl, const_comp, hσm]
  let j₀ : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := i₀ ≫ ∂Δ[n + 1].ι
  have hj₀ : j₀ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := const_comp _ _
  let v : Δ[1] ⊗ Δ[n + 1] ⟶ S := contraction (n + 1) ≫ τ ≫ q
  let v' : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ S := (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ v
  have hv₁ : endIncl 1 Δ[n + 1] ≫ v = τ ≫ q := by
    rw [← Category.assoc, endIncl_one_contraction, Category.id_comp]
  have hσq : cod σ ≫ p = ∂Δ[n + 1].ι ≫ τ ≫ q := by
    rw [← src_comp_proj, hσ, Category.assoc]
  have hj₀τ : j₀ ≫ τ = mp ≫ src q p G := by
    rw [Category.assoc, ← hσ, Category.assoc]
  have hpt : (Δ[1] : SSet.{u}) ◁ j₀ ≫ v = snd _ _ ≫ j₀ ≫ τ ≫ q := by
    rw [hj₀, ← Category.assoc, whiskerLeft_const_contraction, ← Category.assoc,
      ← Category.assoc, comp_const]
    rfl
  -- the simplex of `C` moved into the fibre
  obtain ⟨τ₁, hτ₁q, hτ₁₀, hτ₁₁, hτ₁c⟩ := hC j₀ τ v (snd _ _ ≫ j₀ ≫ τ) hv₁
    (by rw [Category.assoc, Category.assoc, hpt]) (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by rw [cylinderEdge_snd]; exact hC₀ _)
  -- the boundary of `D` moved into the fibre
  obtain ⟨d₁, hd₁p, hd₁₀, hd₁₁, hd₁c⟩ := hD i₀ (cod σ) v' (snd _ _ ≫ i₀ ≫ cod σ)
    (by rw [← endIncl_naturality_assoc, hv₁, hσq])
    (by
      rw [Category.assoc, Category.assoc, hσq, ← whiskerLeft_comp_assoc]
      exact hpt.symm)
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by rw [cylinderEdge_snd]; exact hD₀ _)
  -- the arrows moved into the fibre
  let u : Fin 2 → (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ C) :=
    ![(Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ τ₁, d₁ ≫ G]
  let w : Δ[1] ⊗ (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ S := (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ v'
  obtain ⟨H₁, hH₁q, hH₁u, hH₁c, hH₁₁⟩ := hC.exists_square i₀ u (snd _ _ ≫ arrow mp) (arrow σ) w
    (fun ε => by
      rw [whiskerLeft_snd_assoc]
      match ε with
      | 0 =>
        change _ = (Δ[1] : SSet.{u}) ◁ i₀ ≫ (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ τ₁
        rw [← whiskerLeft_comp_assoc, hτ₁₀, endIncl_zero_arrow, hj₀τ]
      | 1 =>
        change _ = (Δ[1] : SSet.{u}) ◁ i₀ ≫ d₁ ≫ G
        rw [← Category.assoc _ d₁, hd₁₀, endIncl_one_arrow, cod_comp, Category.assoc,
          Category.assoc, Category.assoc])
    (fun ε => by
      match ε with
      | 0 =>
        change endIncl 1 _ ≫ (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ τ₁ = _
        rw [← endIncl_naturality_assoc, hτ₁₁, endIncl_zero_arrow, hσ]
      | 1 =>
        change endIncl 1 _ ≫ d₁ ≫ G = _
        rw [reassoc_of% hd₁₁, endIncl_one_arrow])
    (by rw [lift_snd_assoc, Category.id_comp, arrow_comp])
    (fun ε => by
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match ε with
      | 0 =>
        change ((Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ τ₁) ≫ q = _
        rw [Category.assoc, hτ₁q]
      | 1 =>
        change (d₁ ≫ G) ≫ q = _
        rw [Category.assoc, hG, hd₁p])
    (by
      rw [← whiskerLeft_comp_assoc _ ((Δ[1] : SSet.{u}) ◁ i₀), whiskerLeft_snd,
        whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc _ i₀, hpt, whiskerLeft_snd_assoc,
        Category.assoc, arrow_comp_proj, cod_comp, Category.assoc, hσq]
      simp only [Category.assoc, j₀])
    (by rw [← endIncl_naturality_assoc, ← endIncl_naturality_assoc, hv₁, arrow_comp_proj, hσq])
    (fun ε k => by
      match ε with
      | 0 =>
        change 𝒞 (cylinderEdge ((Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ τ₁) k)
        rw [cylinderEdge_whiskerLeft]
        exact hτ₁c _
      | 1 =>
        change 𝒞 (cylinderEdge (d₁ ≫ G) k)
        rw [cylinderEdge_comp]
        exact hG₁ _ (hd₁c k))
    (fun k => by rw [cylinderEdge_snd]; exact hC₀ _)
  -- the moved data in the fibre and its filler
  let τ₀ : Δ[n + 1] ⟶ C := endIncl 0 Δ[n + 1] ≫ τ₁
  let d₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ D := endIncl 0 _ ≫ d₁
  let s₀ : S _⦋0⦌ := q.app _ ((src q p G).app _ m)
  have hv₀ : endIncl 0 Δ[n + 1] ≫ v = SSet.const s₀ := by
    rw [← Category.assoc, endIncl_zero_contraction, const_comp]
    refine congrArg _ ?_
    refine Eq.trans ?_ (congrArg (fun z => q.app _ ((src q p G).app _ z)) hσm)
    refine Eq.trans ?_ (congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ C =>
      q.app _ (f.app _ (boundaryVertex n 0))) hσ.symm)
    rfl
  obtain ⟨σ₀, hσ₀d, hσ₀a⟩ := exists_lift (q := q) (p := p) (G := G) d₀
    (endIncl 0 _ ≫ H₁)
    (by rw [endIncl_naturality_assoc, hH₁u 1]; rfl)
    (by
      rw [Category.assoc, hH₁q, ← endIncl_naturality_assoc, Category.assoc, hd₁p])
  obtain ⟨l₀, hl₀σ, hl₀τ⟩ := hm n σ₀ τ₀
    (by
      rw [← endIncl_zero_arrow, hσ₀a, endIncl_naturality_assoc, hH₁u 0,
        endIncl_naturality_assoc]
      rfl)
    (by
      have h : i₀ ≫ σ₀ = mp := by
        refine hom_ext ?_ ?_
        · rw [cod_comp, hσ₀d, endIncl_naturality_assoc, hd₁₀, lift_snd_assoc, Category.id_comp,
            cod_comp]
        · rw [arrow_comp, hσ₀a, endIncl_naturality_assoc, hH₁c, lift_snd_assoc, Category.id_comp]
      rw [hmp, const_comp] at h
      exact SSet.yonedaEquiv.symm.injective (by
        rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, h]))
    (by rw [Category.assoc, hτ₁q, hv₀])
  -- moving the filler back
  have hdsimplex : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨d₂, hd₂σ, hd₂₀, hd₂p⟩ := exists_lift_homotopy_zero (p := p) ∂Δ[n + 1] hdsimplex d₁
    (cod l₀) v
    (by rw [← cod_comp, hl₀σ, hσ₀d])
    hd₁p
    (by rw [← src_comp_proj, hl₀τ, Category.assoc, hτ₁q])
    (fun k b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b,
          hdsimplex _⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = i₀.app _ (stdSimplex.obj₀Equiv.symm 0) :=
        Subtype.ext (map_const_zero_eq b hb)
      refine (congrArg (fun z => IsCoCartesianEdge p (cylinderEdge d₁ z)) e).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hd₁₀, cylinderEdge_snd]
      exact isCoCartesianEdge_σ_zero' inferInstance _)
  let u' : Fin 2 → (Δ[1] ⊗ (Δ[n + 1] : SSet.{u}) ⟶ C) := ![τ₁, d₂ ≫ G]
  obtain ⟨H₂, hH₂q, hH₂u, hH₂c, -⟩ := exists_lift_square_zero (q := q) ∂Δ[n + 1] hdsimplex u' H₁
    (arrow l₀) ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ v)
    (fun ε => by
      rw [hH₁u]
      match ε with
      | 0 => rfl
      | 1 =>
        change d₁ ≫ G = (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ d₂ ≫ G
        rw [reassoc_of% hd₂σ])
    (fun ε => by
      match ε with
      | 0 => rw [endIncl_zero_arrow, hl₀τ]; rfl
      | 1 =>
        change endIncl 0 _ ≫ d₂ ≫ G = _
        rw [reassoc_of% hd₂₀, endIncl_one_arrow])
    (by rw [← arrow_comp, hl₀σ, hσ₀a])
    (fun ε => by
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match ε with
      | 0 => exact hτ₁q
      | 1 =>
        change (d₂ ≫ G) ≫ q = v
        rw [Category.assoc, hG, hd₂p])
    (by
      rw [hH₁q, ← whiskerLeft_comp_assoc _ ((Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι), whiskerLeft_snd,
        whiskerLeft_comp_assoc])
    (by rw [arrow_comp_proj, ← src_comp_proj, hl₀τ, ← endIncl_naturality_assoc, Category.assoc,
      hτ₁q])
    (fun k b hb t => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b,
          hdsimplex _⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = i₀.app _ (stdSimplex.obj₀Equiv.symm 0) :=
        Subtype.ext (map_const_zero_eq b hb)
      refine (congrArg (fun z => IsCoCartesianEdge q (cylinderEdge H₁ (t, z))) e).mpr ?_
      let z : (Δ[1] ⊗ Δ[0] : SSet.{u}) _⦋0⦌ := (t, stdSimplex.obj₀Equiv.symm 0)
      have h := cylinderEdge_whiskerLeft ((Δ[1] : SSet.{u}) ◁ i₀) H₁ z
      rw [hH₁c, cylinderEdge_snd] at h
      refine (congrArg (IsCoCartesianEdge q) h).mp ?_
      exact isCoCartesianEdge_σ_zero' inferInstance _)
  obtain ⟨l, hld, hla⟩ := exists_lift (q := q) (p := p) (G := G) (endIncl 1 _ ≫ d₂)
    (endIncl 1 _ ≫ H₂) (by rw [endIncl_naturality_assoc, hH₂u 1]; rfl)
    (by rw [Category.assoc, hH₂q, ← endIncl_naturality_assoc, Category.assoc, hd₂p])
  refine ⟨l, hom_ext ?_ ?_, ?_⟩
  · rw [cod_comp, hld, endIncl_naturality_assoc, hd₂σ, hd₁₁]
  · rw [arrow_comp, hla, endIncl_naturality_assoc, hH₂c, hH₁₁]
  · rw [← endIncl_zero_arrow, hla, endIncl_naturality_assoc, hH₂u 0]
    exact hτ₁₁

end relComma

end InfinityCat
