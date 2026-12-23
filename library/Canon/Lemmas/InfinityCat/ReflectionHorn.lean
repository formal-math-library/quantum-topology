import Canon.InfinityCat.Simplices
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction

/-!
# Horns at a reflection

Let `P` be a set of objects of a quasicategory `X`, with a map `L` to the full subcategory on
`P`, transformations `η` from the identity and `ε` to the identity and a triangle identity, so
that `L` is left adjoint to the inclusion.  An edge `g : w ⟶ y` with `y` in `P` whose transpose
`L w ⟶ y` is invertible is initial among the edges from `w` to objects in `P`: a horn at the
vertex `0` on `g` with all other vertices in `P` has a filler.  The horn is a retract of a
cylinder, and on the cylinder the missing face is given by the universal property of the unit.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.4 and Lemma 5.2.7.6.

## Main results

* `InfinityCat.exists_fill_horn_of_reflection`: the horn has a filler.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (component)

/-- The retraction of the cylinder on a simplex that is the identity at the end `1` and moves the
vertex `1` to the vertex `0` at the end `0`. -/
def hornCylinder (n : ℕ) : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
  mapOfPair ⟨fun v => if v.1 = 1 ∧ v.2 = 0 then 0 else v.1, fun v v' h => by
    dsimp only
    split_ifs with hv hv' hv'
    · exact le_rfl
    · exact Fin.zero_le _
    · refine (Fin.le_zero_iff.1 ?_).le
      by_contra hne
      exact hv ⟨le_antisymm (h.1.trans hv'.1.le)
        (Fin.one_le_of_ne_zero fun e => hne (e ▸ le_rfl)),
        le_antisymm (h.2.trans hv'.2.le) (Fin.zero_le _)⟩
    · exact h.1⟩

/-- The values of the cylinder. -/
theorem hornCylinder_app (n : ℕ) {d : SimplexCategoryᵒᵖ} (z : (Δ[n + 2] : SSet.{u}).obj d)
    (t : (Δ[1] : SSet.{u}).obj d) (l) :
    stdSimplex.asOrderHom ((hornCylinder n).app d (z, t)) l =
      if stdSimplex.asOrderHom z l = 1 ∧ stdSimplex.asOrderHom t l = 0 then 0
        else stdSimplex.asOrderHom z l :=
  rfl

/-- At the end `1` the cylinder is the identity. -/
theorem ι₁_hornCylinder (n : ℕ) : ι₁ ≫ hornCylinder.{u} n = 𝟙 _ := by
  ext d z
  exact asOrderHom_injective fun l => if_neg fun h => absurd h.2 (Fin.zero_ne_one).symm

/-- On the horn the cylinder stays in the horn. -/
theorem hornCylinder_app_mem (n : ℕ) {d : SimplexCategoryᵒᵖ} {z : (Δ[n + 2] : SSet.{u}).obj d}
    (hz : z ∈ (Λ[n + 2, 0]).obj d) (t : (Δ[1] : SSet.{u}).obj d) :
    (hornCylinder n).app d (z, t) ∈ (Λ[n + 2, 0]).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hz ⊢
  obtain ⟨j, hj⟩ := hz
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists] at hj
  refine ⟨j, ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
  refine ⟨fun l => ?_, hj.2⟩
  rw [hornCylinder_app]
  split_ifs
  exacts [fun e => hj.2 e.symm, hj.1 l]

/-- At the end `0` the cylinder avoids the vertex `1`, so it lies in the horn. -/
theorem ι₀_hornCylinder_mem (n : ℕ) {d : SimplexCategoryᵒᵖ} (z : (Δ[n + 2] : SSet.{u}).obj d) :
    (ι₀ ≫ hornCylinder n).app d z ∈ (Λ[n + 2, 0]).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  refine ⟨1, ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
  refine ⟨fun l => ?_, Fin.zero_ne_one.symm⟩
  change (if stdSimplex.asOrderHom z l = 1 ∧ (0 : Fin 2) = 0 then (0 : Fin (n + 3))
    else stdSimplex.asOrderHom z l) ≠ 1
  split_ifs with h
  exacts [Fin.zero_ne_one, fun e => h ⟨e, rfl⟩]

/-- The face opposite the vertex `0` sends the boundary into the horn at `0`. -/
theorem δ_zero_app_mem_horn (n : ℕ) {d : SimplexCategoryᵒᵖ}
    {b : (Δ[n + 1] : SSet.{u}).obj d} (hb : b ∈ (∂Δ[n + 1]).obj d) :
    (stdSimplex.δ (0 : Fin (n + 3))).app d b ∈ (Λ[n + 2, 0]).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  obtain ⟨j, hj⟩ := not_forall.1 (show ¬ Function.Surjective (stdSimplex.asOrderHom b) from hb)
  refine ⟨j.succ, ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
  exact ⟨fun l e => hj ⟨l, Fin.succ_injective _ e⟩, Fin.succ_ne_zero j⟩

variable {X : SSet.{u}} [Quasicategory X] {P : Set (X _⦋0⦌)}

/-- A horn at the vertex `0` whose initial edge has invertible transpose and whose other vertices
lie in the reflective set `P` has a filler. -/
theorem exists_fill_horn_of_reflection [Quasicategory (fullSubcomplex X P : SSet.{u})]
    (L : X ⟶ (fullSubcomplex X P : SSet.{u})) (η : X ⊗ Δ[1] ⟶ X)
    (ε : (fullSubcomplex X P : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u}))
    (hη₀ : ι₀ ≫ η = 𝟙 X) (hη₁ : ι₁ ≫ η = L ≫ (fullSubcomplex X P).ι)
    (hε₀ : ι₀ ≫ ε = (fullSubcomplex X P).ι ≫ L) (hε₁ : ι₁ ≫ ε = 𝟙 _)
    (htri : ∃ σ : (fullSubcomplex X P : SSet.{u}) ⊗ Δ[2] ⟶ X,
      (_ ◁ stdSimplex.δ 2) ≫ σ = ((fullSubcomplex X P).ι ▷ Δ[1]) ≫ η ∧
      (_ ◁ stdSimplex.δ 0) ≫ σ = ε ≫ (fullSubcomplex X P).ι ∧
      (_ ◁ stdSimplex.δ 1) ≫ σ = fst _ Δ[1] ≫ (fullSubcomplex X P).ι)
    {w : X _⦋0⦌} {y : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} (g : Edge w y.1)
    (hg : IsIso (Truncated.HomotopyCategory.homMk (g.map L).toTruncated ≫
      Truncated.HomotopyCategory.homMk (component ε hε₀ hε₁ y).toTruncated))
    (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (hσ₀ : σ₀.app _ (hornInitialEdge n) = g.edge)
    (hP : ∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 →
      σ₀.app _ v ∈ P) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ := by
  -- the horn on the cylinder
  let a : (Λ[n + 2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    Subcomplex.lift (Λ[n + 2, 0].ι ▷ Δ[1] ≫ hornCylinder n)
      (by rintro d _ ⟨⟨z, t⟩, rfl⟩; exact hornCylinder_app_mem n z.2 t) ≫ σ₀
  let b₀ : Δ[n + 2] ⟶ X :=
    Subcomplex.lift (ι₀ ≫ hornCylinder n)
      (by rintro d _ ⟨z, rfl⟩; exact ι₀_hornCylinder_mem n z) ≫ σ₀
  have ha₁ : ι₁ ≫ a = σ₀ := by
    ext d ⟨z, hz⟩
    exact congrArg (σ₀.app d) (Subtype.ext
      (congrArg (fun φ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] => φ.app d z) (ι₁_hornCylinder n)))
  -- the missing face
  let δΛ : (∂Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 2, 0] :=
    Subcomplex.lift (∂Δ[n + 1].ι ≫ stdSimplex.δ (0 : Fin (n + 3)))
      (by rintro d _ ⟨b, rfl⟩; exact δ_zero_app_mem_horn n b.2)
  let e : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X := δΛ ▷ Δ[1] ≫ a
  have he₁ : ι₁ ≫ e = δΛ ≫ σ₀ := by rw [ι₁_comp_assoc, ha₁]
  let x : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift (δΛ ≫ σ₀) (range_le_fullSubcomplex _ fun b => hP _ fun h => by
      have h' := congrArg (fun z => stdSimplex.asOrderHom z 0) h
      exact Fin.succ_ne_zero _ h')
  let τ : Δ[n + 1] ⟶ X := stdSimplex.δ (0 : Fin (n + 3)) ≫ b₀
  have he₀ : ι₀ ≫ e = ∂Δ[n + 1].ι ≫ τ := rfl
  obtain ⟨x', e', -, he', h₀, h₁⟩ := exists_arrow_extension_unit η ε hη₀ hη₁ hε₀ hε₁ htri
    ∂Δ[n + 1] (fun b => by simp [boundary_obj_eq_univ]) x τ e he₀
    (he₁.trans (Subcomplex.lift_ι _ _).symm) fun m b _ hb => by
      refine isIso_homMk_comp_congr ?_ ?_ hg
      · change L.app _ g.edge = SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ e ≫ L)
        rw [map_const_first_boundary hb _, ← Category.assoc, SSet.yonedaEquiv_comp, ← hσ₀]
        refine congrArg (L.app _) (congrArg (σ₀.app _) (Subtype.ext (asOrderHom_injective
          fun l => ?_)))
        fin_cases l <;> rfl
      · change _ = SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ x ▷ Δ[1] ≫ ε)
        rw [map_const_first_boundary hb _, lift_whiskerRight_assoc, const_comp]
        refine congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ ε))
          (Subtype.ext ?_)
        refine g.tgt_eq.symm.trans ?_
        rw [← hσ₀, ← δ_naturality_apply]
        exact congrArg (σ₀.app _) (Subtype.ext (asOrderHom_injective fun l => by fin_cases l; rfl))
  -- glued to the horn
  let T : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}).Subcomplex := (∂Δ[n + 2]).preimage (fst _ _)
  let S₁ : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}).Subcomplex := (Λ[n + 2, 0]).preimage (fst _ _)
  let S₂ : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (stdSimplex.face ({0}ᶜ : Finset (Fin (n + 3)))).preimage (fst _ _)
  have hface : ∀ {d : SimplexCategoryᵒᵖ} {z : (Δ[n + 2] : SSet.{u}).obj d},
      z ∈ (stdSimplex.face ({0}ᶜ : Finset (Fin (n + 3)))).obj d →
      (stdSimplex.δ (0 : Fin (n + 3))).app d ((stdSimplex.σ (0 : Fin (n + 2))).app d z) = z :=
    fun {d} z hz => asOrderHom_injective fun l => by
      change (0 : Fin (n + 3)).succAbove
        ((0 : Fin (n + 2)).predAbove (stdSimplex.asOrderHom z l)) = _
      have hne : stdSimplex.asOrderHom z l ≠ 0 := fun h => by
        simpa using hz (Finset.mem_image.2 ⟨l, Finset.mem_univ _, h⟩)
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hne
      rw [← hk, Fin.predAbove_zero_succ, Fin.succAbove_zero]
  have hT : T ≤ S₁ ⊔ S₂ := by
    rintro d ⟨z, t⟩ hzt
    obtain ⟨j, hj⟩ := not_forall.1
      (show ¬ Function.Surjective (stdSimplex.asOrderHom z) from hzt)
    by_cases hj0 : j = 0
    · exact Or.inr fun v hv => by
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_compl.2 fun h => hj ⟨l, (Finset.mem_singleton.1 h).trans hj0.symm⟩
    · refine Or.inl ?_
      change z ∈ (Λ[n + 2, 0]).obj d
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      exact ⟨j, by simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨hj, hj0⟩⟩
  let f₁ : (S₁ : SSet.{u}) ⟶ X :=
    lift (Subcomplex.lift (S₁.ι ≫ fst _ _) (by rintro d _ ⟨z, rfl⟩; exact z.2))
      (S₁.ι ≫ snd _ _) ≫ a
  let f₂ : (S₂ : SSet.{u}) ⟶ X :=
    S₂.ι ≫ stdSimplex.σ (0 : Fin (n + 2)) ▷ Δ[1] ≫ e'
  have he'a : ∀ d (b : (Δ[n + 1] : SSet.{u}).obj d) (hb : b ∈ (∂Δ[n + 1]).obj d) t,
      e'.app d (b, t) = a.app d (⟨_, δ_zero_app_mem_horn n hb⟩, t) := fun d b hb t =>
    congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨b, hb⟩, t)) he'
  obtain ⟨F, hF₁, hF₂⟩ := exists_glue S₁ S₂ T hT f₁ f₂ fun d ⟨z, t⟩ h₁' h₂' => by
    have hσz : (stdSimplex.σ (0 : Fin (n + 2))).app d z ∈ (∂Δ[n + 1]).obj d := fun hs => by
      have h₁'' : z ∈ (Λ[n + 2, 0]).obj d := h₁'
      rw [mem_horn_iff] at h₁''
      refine h₁'' (Set.eq_univ_of_forall fun j => ?_)
      by_cases hj : j = 0
      · exact Or.inr hj
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
        obtain ⟨l, hl⟩ := hs k
        refine Or.inl ⟨l, ?_⟩
        have := congrArg (fun v => stdSimplex.asOrderHom v l) (hface h₂')
        exact this.symm.trans ((congrArg ((0 : Fin (n + 3)).succAbove) hl).trans
          (Fin.succAbove_zero_apply k))
    refine Eq.trans ?_ (he'a d _ hσz t).symm
    exact congrArg (a.app d) (Prod.ext (Subtype.ext (hface h₂').symm) rfl)
  let c : (∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    (Subcomplex.lift (∂Δ[n + 2].ι ▷ Δ[1]) (by rintro d _ ⟨z, rfl⟩; exact z.1.2) :
      _ ⟶ (T : SSet.{u})) ≫ F
  have hc₁ : ∀ d (z : (Δ[n + 2] : SSet.{u}).obj d) (hz : z ∈ (∂Δ[n + 2]).obj d)
      (hz' : z ∈ (Λ[n + 2, 0]).obj d) t, c.app d (⟨z, hz⟩, t) = a.app d (⟨z, hz'⟩, t) :=
    fun d z hz hz' t => hF₁ d (z, t) _ hz'
  obtain ⟨φ, hφc, hφ₀⟩ := exists_cylinder_extension_zero ∂Δ[n + 2]
    (fun b => by simp [boundary_obj_eq_univ]) c b₀ (by
      ext d ⟨z, hz⟩
      have hzT : (ι₀ : (Δ[n + 2] : SSet.{u}) ⟶ _).app d z ∈ T.obj d := hz
      rcases hT d hzT with h | h
      · exact hc₁ d z hz h _
      · refine (hF₂ d _ _ h).trans ?_
        refine (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ X => φ.app d
          ((stdSimplex.σ (0 : Fin (n + 2))).app d z)) h₀).trans ?_
        exact congrArg (b₀.app d) (hface h))
    fun m b hb hbA => by
      refine ⟨(Edge.InvStruct.invStructId (σ₀.app _ ⟨stdSimplex.obj₀Equiv.symm 0,
        by simp [horn_obj_eq_univ]⟩)).ofEq ?_⟩
      refine Eq.trans (σ_naturality_apply σ₀ 0 _).symm ?_
      have hz : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
          stdSimplex.obj₀Equiv.symm 0 := map_const_zero_eq b hbA
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ c).symm
      refine Eq.trans ?_ (hc₁ _ _ _ ?_ _).symm
      · refine congrArg (σ₀.app _) (Subtype.ext (asOrderHom_injective fun l => ?_))
        simp only [hz]
        fin_cases l <;> rfl
      · simp only [hz]
        rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
        refine ⟨1, ?_⟩
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
        exact ⟨fun l h => Fin.zero_ne_one h, Fin.zero_ne_one.symm⟩
  refine ⟨ι₁ ≫ φ, ?_⟩
  rw [← ha₁]
  ext d ⟨z, hz⟩
  have hz' : z ∈ (∂Δ[n + 2]).obj d := fun hs =>
    ((mem_horn_iff _ _).1 hz) (Set.eq_univ_of_forall fun j => Or.inl (hs j))
  exact (congrArg (fun ψ : (∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1] ⟶ X => ψ.app d
    (⟨z, hz'⟩, ((ι₁ : (Δ[n + 2] : SSet.{u}) ⟶ _).app d z).2)) hφc).trans (hc₁ d z hz' hz _)

end InfinityCat
