import Canon.Lemmas.InfinityCat.CommutativeModules.HornSimplex
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# Edges of modules over inert maps

An edge of modules over commutative algebras over an inert map `φ` is coCartesian as soon as it
sends the arrows of semi-inert maps with constant target to coCartesian edges.  Over a horn on
such an edge, precomposing the semi-inert maps at the position `1` with `φ` is homotopic to the
identity by arrows of this kind and has values in the horn, so the given values extend by lifting
this homotopy (compare Lurie, *Higher algebra*, Proposition 3.3.3.18).

## Main results

* `InfinityCat.commutativeModules.isCoCartesianEdge_proj_of_inert`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace FinPtd

variable {a b c : FinPtd.{u}} {f : a ⟶ b} {g : b ⟶ c}

/-- An inert map followed by a semi-inert one is semi-inert. -/
theorem IsInert.isSemiInert_comp (hf : IsInert f) (hg : IsSemiInert g) :
    IsSemiInert (f ≫ g) := fun i i' h hne ↦ by
  change (f i).bind g = (f i').bind g at h
  change (f i).bind g ≠ none at hne
  cases hi : f i with
  | none => exact absurd (by rw [hi]; rfl) hne
  | some j =>
    cases hi' : f i' with
    | none => exact absurd (h.trans (by rw [hi']; rfl)) hne
    | some j' =>
      rw [hi, hi'] at h
      rw [hi] at hne
      obtain rfl : j = j' := hg j j' h hne
      exact (hf j).unique hi hi'

/-- A map followed by a null one is null. -/
theorem IsNull.comp_left (hg : IsNull g) : IsNull (f ≫ g) := fun i ↦ by
  change (f i).bind g = none
  cases f i
  · rfl
  · exact hg _

end FinPtd

namespace SemiInertOver

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} (n + 2)}

/-- There is a position after the start other than a given one. -/
theorem exists_ne_zero_ne (l : Fin (n + 3)) : ∃ l' : Fin (n + 3), l' ≠ 0 ∧ l' ≠ l := by
  by_cases h : l = 1
  · refine ⟨⟨2, by omega⟩, fun e ↦ by simpa using congrArg Fin.val e, fun e ↦ ?_⟩
    simpa [h] using congrArg Fin.val e
  · exact ⟨1, one_ne_zero, Ne.symm h⟩

/-- At time `0` the position `1` is moved to the start. -/
def startLev (t : Fin 2) (l : Fin (n + 3)) : Fin (n + 3) :=
  if t = 0 ∧ l = 1 then 0 else l

theorem startLev_le (t : Fin 2) (l : Fin (n + 3)) : startLev t l ≤ l := by
  unfold startLev
  split_ifs
  · exact Fin.zero_le _
  · exact le_rfl

theorem startLev_mono {t t' : Fin 2} {l l' : Fin (n + 3)} (ht : t ≤ t') (hl : l ≤ l') :
    startLev t l ≤ startLev t' l' := by
  unfold startLev
  split_ifs with h h' h'
  · exact le_rfl
  · exact Fin.zero_le _
  · have ht' : t = 0 := le_antisymm (ht.trans h'.1.le) (Fin.zero_le _)
    refine (Fin.le_def.2 ?_)
    have h₁ : l ≠ 1 := fun e ↦ h ⟨ht', e⟩
    have h₂ : l ≤ 1 := hl.trans h'.2.le
    have h₁' : (l : ℕ) ≠ 1 := fun e ↦ h₁ (Fin.ext (e.trans (Fin.val_one _).symm))
    rw [Fin.le_def, Fin.val_one] at h₂
    rw [Fin.val_zero]
    omega
  · exact hl

variable (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (n + 3))))))

theorem startLev_eq (t : Fin 2) (l : Fin (n + 3)) :
    startLev t l = l ∨ startLev t l = 0 ∧ l = 1 := by
  unfold startLev
  split_ifs with h
  · exact Or.inr ⟨rfl, h.2⟩
  · exact Or.inl rfl

include hφ in
theorem isSemiInert_map_startLev (t : Fin 2) (a : SemiInertOver σ) :
    FinPtd.IsSemiInert (σ.map (homOfLE (startLev_le t a.obj.left)) ≫ a.obj.hom) := by
  have key : ∀ {l l' : Fin (n + 3)} (g : l ⟶ l'), (l = l' ∨ l = 0 ∧ l' = 1) →
      ∀ {T : FinPtd.{u}} (β : σ.obj l' ⟶ T), FinPtd.IsSemiInert β →
        FinPtd.IsSemiInert (σ.map g ≫ β) := by
    rintro l l' g (rfl | ⟨rfl, rfl⟩) T β hβ
    · rwa [Subsingleton.elim g (𝟙 l), σ.map_id, Category.id_comp]
    · rw [Subsingleton.elim g (homOfLE (Fin.zero_le _))]
      exact hφ.isSemiInert_comp hβ
  exact key _ (startLev_eq t _) _ a.property

/-- The semi-inert maps at the position `1` are precomposed with the first map, from time `1`
back to time `0`. -/
def startShift : Fin 2 × SemiInertOver σ ⥤ SemiInertOver σ where
  obj p := ⟨{ left := startLev p.1 p.2.obj.left, right := p.2.obj.right,
              hom := σ.map (homOfLE (startLev_le p.1 p.2.obj.left)) ≫ p.2.obj.hom },
    isSemiInert_map_startLev hφ p.1 p.2⟩
  map {p p'} g := ObjectProperty.homMk
    { left := homOfLE (startLev_mono (leOfHom g.1) (leOfHom g.2.hom.left))
      right := g.2.hom.right
      w := by
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [← σ.map_comp]
        refine ((congrArg (σ.map · ≫ p'.2.obj.hom) (Subsingleton.elim _
          (homOfLE (startLev_le p.1 p.2.obj.left) ≫ g.2.hom.left))).trans ?_)
        rw [σ.map_comp, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) g.2.hom.w }

/-- The shift fixes the maps at a position that it keeps. -/
theorem startShift_obj_eq {t : Fin 2} {a : SemiInertOver σ} (h : startLev t a.obj.left = a.obj.left) :
    (startShift hφ).obj (t, a) = a := by
  have key : ∀ (l : Fin (n + 3)) (g : l ⟶ a.obj.left), l = a.obj.left →
      ({ left := l, right := a.obj.right, hom := σ.map g ≫ a.obj.hom } :
        Comma σ (𝟭 FinPtd.{u})) = a.obj := by
    rintro l g rfl
    rw [Subsingleton.elim g (𝟙 _), σ.map_id, Category.id_comp]
  exact ObjectProperty.FullSubcategory.ext (key _ _ h)

/-- A chain of one arrow between equal maps which is the identity at the targets is degenerate. -/
theorem eq_σ_δ_of_right_eq (z : (nerve (SemiInertOver σ)) _⦋1⦌)
    (e : (z : ComposableArrows (SemiInertOver σ) 1).obj 1 =
      (z : ComposableArrows (SemiInertOver σ) 1).obj 0)
    (hr : (ComposableArrows.hom (z : ComposableArrows (SemiInertOver σ) 1)).hom.right =
      eqToHom (congrArg (fun a : SemiInertOver σ ↦ a.obj.right) e.symm)) :
    z = (nerve (SemiInertOver σ)).σ 0 ((nerve (SemiInertOver σ)).δ 1 z) := by
  have key : ∀ {a b : SemiInertOver σ} (f : a ⟶ b) (e : a = b),
      f.hom.right = eqToHom (congrArg (fun a : SemiInertOver σ ↦ a.obj.right) e) →
        f = eqToHom e := by
    intro a b f e h
    subst e
    exact ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) h)
  refine ComposableArrows.ext₁ rfl e ((key _ e.symm hr).trans ?_)
  let c : ComposableArrows (SemiInertOver σ) 1 := z
  change _ = eqToHom rfl ≫ c.map (𝟙 0) ≫ eqToHom e.symm
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, eqToHom_trans]
  rfl

/-- The shift as a homotopy. -/
def startHomotopy : Δ[1] ⊗ nerve (SemiInertOver σ) ⟶ nerve (SemiInertOver σ) where
  app m := ↾fun p ↦ Functor.prod' (stdSimplex.asOrderHom p.1).monotone.functor
    (p.2 : ComposableArrows (SemiInertOver σ) m.unop.len) ⋙ startShift hφ
  naturality _ _ _ := rfl

/-- The shift keeps the targets. -/
theorem startHomotopy_target :
    startHomotopy hφ ≫ target σ = snd _ _ ≫ target σ := rfl

/-- The shift ends at the identity. -/
theorem startHomotopy_one :
    lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (nerve (SemiInertOver σ))) ≫ startHomotopy hφ =
      𝟙 _ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let c : ComposableArrows (SemiInertOver σ) m.unop.len := z
  have h : ∀ a : SemiInertOver σ, (startShift hφ).obj (1, a) = a := fun a ↦
    startShift_obj_eq hφ (if_neg fun h ↦ one_ne_zero h.1)
  have hF : Functor.prod' ((Functor.const (SemiInertOver σ)).obj (1 : Fin 2))
      (𝟭 (SemiInertOver σ)) ⋙ startShift hφ = 𝟭 _ := by
    refine CategoryTheory.Functor.ext h fun a b g ↦ ?_
    refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    refine CommaMorphism.ext (Subsingleton.elim _ _) ?_
    rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (c ⋙ ·) hF

end SemiInertOver

namespace commutativeModules

open SemiInertOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- An edge of modules over an inert map whose values at the arrows with constant target are
coCartesian is coCartesian. -/
theorem isCoCartesianEdge_proj_of_inert [InnerFibration q] (e : (commutativeModules q) _⦋1⦌)
    (hφe : NFin.IsInertEdge ((toFinPointed q).app _ e))
    (he : ∀ (s : semiInertArrows.{u} _⦋1⦌)
      (h : (toFinPointed q).app _ e = semiInertArrows.source.app _ s),
      (∃ T, semiInertArrows.target.app _ s = NFin.{u}.σ 0 T) →
        IsCoCartesianEdge q (value e s h)) :
    IsCoCartesianEdge (proj q) e := by
  intro n σ₀ τ hσ₀ hd
  obtain ⟨σ, hσ⟩ : ∃ σ : ComposableArrows FinPtd.{u} (n + 2),
      SSet.yonedaEquiv.symm σ = τ ≫ snd _ _ := ⟨_, SSet.yonedaEquiv.symm_apply_apply _⟩
  let alg : (Δ[n + 2] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) := τ ≫ fst _ _
  have halg : σ₀ ≫ toAlgebras q = Λ[n + 2, 0].ι ≫ alg := by
    rw [← Category.assoc, ← hσ₀, Category.assoc, proj, lift_fst]
  have hchain : σ₀ ≫ toFinPointed q = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm σ := by
    rw [hσ, ← Category.assoc, ← hσ₀, Category.assoc, proj, lift_snd]
  have hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (n + 3))))) := by
    rw [← hd] at hφe
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hchain (op ⦋1⦌)) (hornInitialEdge n)
    exact (congrArg NFin.IsInertEdge h).mp hφe
  -- the given part
  let arr : nerve (SemiInertOver σ) ⟶ semiInertArrows.{u} := nerveMap (toArrows σ)
  let A : (nerve (SemiInertOver σ)).Subcomplex :=
    (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).preimage (toSimplex σ)
  let toH : (A : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ toSimplex σ) (by rintro m - ⟨z, rfl⟩; exact z.2)
  let Nl := semiInertArrows.null.preimage arr
  let S := A ⊔ Nl
  have hA : (toH ≫ σ₀) ≫ toFinPointed q = (A.ι ≫ arr) ≫ semiInertArrows.source := by
    rw [Category.assoc, hchain, Category.assoc]
    exact congrArg (A.ι ≫ ·) (toSimplex_comp_yonedaEquiv_symm σ)
  let uN : (Nl : SSet.{u}) ⟶ C :=
    lift (Nl.ι ≫ toSimplex σ ≫ alg) (Nl.ι ≫ arr ≫ semiInertArrows.target) ≫ algebraEval q
  obtain ⟨u, huA, huN⟩ := exists_glue A Nl S le_rfl (valueMap q (toH ≫ σ₀) (A.ι ≫ arr) hA) uN
    fun m z hzA hzN ↦
      (value_of_mem_null ((toH ≫ σ₀).app m ⟨z, hzA⟩) (arr.app m z) hzN _).trans
        (congrArg (fun a ↦ (algebraEval q).app m (a, semiInertArrows.target.app m (arr.app m z)))
          (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) (toH.app m ⟨z, hzA⟩)))
  have hu : u ≫ q = S.ι ≫ target σ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    rcases hz with hzA | hzN
    · refine (congrArg (q.app m) (huA m z _ hzA)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueMap_comp _ _ hA) m) ⟨z, hzA⟩
    · refine (congrArg (q.app m) (huN m z _ hzN)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (algebraEval_comp q) m) _
  -- chains that miss a position after the start lie over the horn
  have memA : ∀ {m : SimplexCategoryᵒᵖ} (z : (nerve (SemiInertOver σ)).obj m) (l : Fin (n + 3)),
      l ≠ 0 → (∀ k, lev ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj k) ≠ l) →
      z ∈ A.obj m := fun z l hl h ↦
    (Set.ne_univ_iff_exists_notMem _).2 ⟨l, fun hh ↦ hh.elim (fun ⟨k, hk⟩ ↦ h k hk) hl⟩
  let H := startHomotopy hφ
  have hS : ∀ {m : SimplexCategoryᵒᵖ} (p : (Δ[1] ⊗ nerve (SemiInertOver σ) : SSet.{u}).obj m),
      p.2 ∈ S.obj m → H.app m p ∈ S.obj m := by
    rintro m ⟨t, z⟩ (hzA | hzN)
    · obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hzA
      refine Or.inl (memA _ l (fun e ↦ hl (Or.inr e)) fun k e ↦ ?_)
      rcases startLev_eq (stdSimplex.asOrderHom t k)
        (lev ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj k)) with h | ⟨h, -⟩
      · exact hl (Or.inl ⟨k, h.symm.trans e⟩)
      · exact hl (Or.inr (e.symm.trans h))
    · exact Or.inr fun k ↦ FinPtd.IsNull.comp_left (hzN k)
  let g : Δ[1] ⊗ (S : SSet.{u}) ⟶ C :=
    Subcomplex.lift (_ ◁ S.ι ≫ H) (by rintro m - ⟨⟨t, z⟩, rfl⟩; exact hS _ z.2) ≫ u
  have h₀ : ∀ {m : SimplexCategoryᵒᵖ} (z : (nerve (SemiInertOver σ)).obj m),
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ H).app m z ∈ A.obj m := fun z ↦
    memA _ 1 one_ne_zero fun k e ↦ by
      change startLev 0 _ = 1 at e
      unfold startLev at e
      split_ifs at e with h
      · exact zero_ne_one e
      · exact h ⟨rfl, e⟩
  let w : nerve (SemiInertOver σ) ⟶ C :=
    Subcomplex.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ H)
      (by rintro m - ⟨z, rfl⟩; exact (Or.inl (h₀ z) : _ ∈ S.obj m)) ≫ u
  have hgv : g ≫ q = Δ[1] ◁ S.ι ≫ snd _ _ ≫ target σ := by
    rw [Category.assoc, hu, ← startHomotopy_target hφ]
    rfl
  have hwv : w ≫ q = lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫
      snd _ _ ≫ target σ := by
    rw [Category.assoc, hu, ← startHomotopy_target hφ]
    rfl
  have hedge : ∀ (k : ℕ) (b : (nerve (SemiInertOver σ)) _⦋k + 1⦌),
      b ∉ S.obj (op ⦋k + 1⦌) → ∀ (hb₀ : _ ∈ S.obj (op ⦋0⦌)),
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (Y := (S : SSet.{u}))
          ⟨(nerve (SemiInertOver σ)).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b, hb₀⟩) ≫
            g)) := by
    intro k b hb hb₀
    let c : ComposableArrows (SemiInertOver σ) (k + 1) := b
    let a := c.obj 0
    let i : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
    let z : (nerve (SemiInertOver σ)) _⦋1⦌ :=
      H.app _ (i, (nerve (SemiInertOver σ)).σ 0 (nerveEquiv.symm a))
    have hlev : lev a ≤ 1 := by
      by_contra hlt
      refine hb (Or.inl (memA _ 1 one_ne_zero fun j e ↦ hlt ?_))
      exact e ▸ leOfHom (c.map (homOfLE (Fin.zero_le j))).hom.left
    have hz : z ∈ S.obj (op ⦋1⦌) := by
      refine Or.inl (memA z ⟨2, by omega⟩ (fun e ↦ by simpa using congrArg Fin.val e)
        fun j e ↦ ?_)
      have h : startLev (stdSimplex.asOrderHom i j) (lev a) = ⟨2, by omega⟩ := e
      have := Fin.le_def.1 (h ▸ (startLev_le (stdSimplex.asOrderHom i j) (lev a)).trans hlev)
      simp at this
    have hgz : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (Y := (S : SSet.{u}))
        ⟨(nerve (SemiInertOver σ)).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b, hb₀⟩) ≫ g) =
        u.app _ ⟨z, hz⟩ := by
      refine congrArg (u.app _) (Subtype.ext (congrArg (H.app _) (Prod.ext rfl ?_)))
      refine (Functor.map_comp_apply (nerve (SemiInertOver σ)) _ _ _).symm.trans ?_
      refine ComposableArrows.ext₁ rfl rfl ?_
      change c.map (homOfLE (le_refl 0)) = eqToHom rfl ≫ 𝟙 a ≫ eqToHom rfl
      rw [show homOfLE (le_refl (0 : Fin (k + 1 + 1))) = 𝟙 0 from rfl, c.map_id]
      simp; rfl
    rw [hgz]
    by_cases hl : lev a = 0
    · have ez : (⟨z, hz⟩ : (S : SSet.{u}) _⦋1⦌) =
          (S : SSet.{u}).σ 0 ((S : SSet.{u}).δ 1 ⟨z, hz⟩) := by
        refine Subtype.ext ?_
        have ho : ∀ t, (startShift hφ).obj (t, a) = a := fun t ↦ startShift_obj_eq hφ (by
          rw [show a.obj.left = 0 from hl]
          exact le_antisymm (startLev_le t 0) (Fin.zero_le _))
        exact eq_σ_δ_of_right_eq z ((ho 1).trans (ho 0).symm) rfl
      have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
      rw [ez, SSet.σ_naturality_apply]
      exact isCoCartesianEdge_σ (inferInstance : InnerFibration q) _
    · have hl₁ : lev a = 1 := le_antisymm hlev (Fin.one_le_of_ne_zero hl)
      have hzA : z ∈ A.obj (op ⦋1⦌) := by
        refine memA z ⟨2, by omega⟩ (fun e ↦ by simpa using congrArg Fin.val e) fun j e ↦ ?_
        have h : startLev (stdSimplex.asOrderHom i j) (lev a) = ⟨2, by omega⟩ := e
        have := Fin.le_def.1 (h ▸ (startLev_le (stdSimplex.asOrderHom i j) (lev a)).trans hlev)
        simp at this
      rw [huA _ z hz hzA]
      have et : toH.app _ ⟨z, hzA⟩ = hornInitialEdge n := by
        refine Subtype.ext (stdSimplex.ext _ _ fun j ↦ ?_)
        fin_cases j
        · change startLev 0 (lev a) = 0
          exact if_pos ⟨rfl, hl₁⟩
        · change startLev 1 (lev a) = 1
          exact (if_neg fun h ↦ one_ne_zero h.1).trans hl₁
      have ef : (toH ≫ σ₀).app _ ⟨z, hzA⟩ = e := (congrArg (σ₀.app _) et).trans hd
      change IsCoCartesianEdge q (value ((toH ≫ σ₀).app _ ⟨z, hzA⟩) (arr.app _ z) _)
      refine (congrArg (IsCoCartesianEdge q) (value_congr ef rfl _)).mpr (he _ _ ⟨nerveEquiv.symm a.obj.right, ?_⟩)
      exact (ComposableArrows.ext₁ rfl rfl (by simp) :
        _ = NFin.{u}.σ 0 (nerveEquiv.symm a.obj.right))
  obtain ⟨L, hLg, hLw, hLv⟩ := exists_lift_homotopy_zero (p := q) S (fun b ↦ by
      obtain ⟨l, hl, hl'⟩ := exists_ne_zero_ne
        (lev ((b : ComposableArrows (SemiInertOver σ) 0).obj 0))
      refine Or.inl (memA b l hl fun j ↦ ?_)
      fin_cases j
      exact hl'.symm) g w (snd _ _ ≫ target σ) (by rfl) hgv hwv
      (fun k b _ hb ↦ hedge k b hb _)
  let G : nerve (SemiInertOver σ) ⟶ C :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ L
  have hG : ∀ m z (hz : z ∈ S.obj m), G.app m z = u.app m ⟨z, hz⟩ := by
    intro m z hz
    let p : (Δ[1] ⊗ (S : SSet.{u}) : SSet.{u}).obj m :=
      (((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (S : SSet.{u}) ⟶ Δ[1]).app m
        (⟨z, hz⟩ : (S : SSet.{u}).obj m)), (⟨z, hz⟩ : (S : SSet.{u}).obj m))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLg m) p).trans ?_
    refine congrArg (u.app m) (Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (startHomotopy_one hφ) m) z
  have hGA : ∀ m z (hzA : z ∈ A.obj m),
      ∃ h, G.app m z = value (σ₀.app m (toH.app m ⟨z, hzA⟩)) (arr.app m z) h := fun m z hzA ↦
    ⟨_, (hG m z (Or.inl hzA)).trans (huA m z _ hzA)⟩
  have hinert : IsInertPreserving σ q G := by
    refine ⟨by rw [Category.assoc, hLv]; rfl, fun a b g hab hg ↦ ?_⟩
    let z : (nerve (SemiInertOver σ)) _⦋1⦌ := (nerve.edgeMk g).edge
    have hzA : z ∈ A.obj (op ⦋1⦌) := by
      obtain ⟨l, hl, hl'⟩ := exists_ne_zero_ne (lev a)
      refine memA z l hl fun j ↦ ?_
      fin_cases j
      · exact hl'.symm
      · exact fun e ↦ hl' (e.symm.trans hab.symm)
    let v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (lev a), by rw [horn_obj_zero]; trivial⟩
    have ev : toH.app _ ⟨z, hzA⟩ = (Λ[n + 2, 0] : SSet.{u}).σ 0 v := by
      refine Subtype.ext (stdSimplex.ext _ _ fun j ↦ ?_)
      fin_cases j
      · rfl
      · exact hab.symm
    obtain ⟨h, e'⟩ := hGA _ z hzA
    refine (congrArg (IsCoCartesianEdge q) (e'.trans (value_congr
      ((congrArg (σ₀.app _) ev).trans (NatTrans.naturality_apply σ₀ _ v)) rfl _))).mpr ?_
    refine isCoCartesianEdge_value _ _ ?_ _
    exact hg
  let Y : CommutativeModuleSimplex q ⦋n + 2⦌ := CommutativeModuleSimplex.ofNerve alg G hinert
    fun m z hz ↦ (hG m z (Or.inr hz)).trans (huN m z _ hz)
  have hhorn : ∀ m (p : (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n + 2] ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj m)
      (hp : p.1.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj m),
      ∃ h', (ofDomain σ ≫ G).app m p = value (σ₀.app m ⟨_, hp⟩) p.1.2 h' := fun m p hp ↦ by
    have e₁ : (toSimplex σ).app m ((ofDomain σ).app m p) = p.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toSimplex σ) m) p
    have e₂ : arr.app m ((ofDomain σ).app m p) = p.1.2 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toArrows σ) m) p
    have hzA : (ofDomain σ).app m p ∈ A.obj m := (congrArg (· ∈ _) e₁).mpr hp
    obtain ⟨h, e'⟩ := hGA m _ hzA
    exact ⟨_, e'.trans (value_congr (congrArg (σ₀.app m) (Subtype.ext e₁)) e₂ h)⟩
  refine ⟨SSet.yonedaEquiv.symm (Y : (commutativeModules q).obj (op ⦋n + 2⦌)), ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    exact map_eq_of_value_eq (Y := (Y : (commutativeModules q).obj (op ⦋n + 2⦌))) halg hchain
      rfl rfl hhorn t
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((proj q).app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_))
    refine Prod.ext rfl ?_
    exact congrArg SSet.yonedaEquiv hσ

end commutativeModules

end InfinityCat
