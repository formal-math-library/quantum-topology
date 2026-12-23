import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting

/-!
# Cones over a map that is equivalent to a projection

Let `(r, F) : M ⟶ A ⊗ N` be an equivalence of quasicategories with `r` an inner fibration.
Cones over the boundary of a simplex that lie over a simplex of `A` extend over the simplex as
soon as `F` carries the cone at the vertex `0` to a colimit cocone: the cones are filled in `N`
and moved to `M` along an inverse of the equivalence that is chosen over `A` (compare Lurie,
*Higher algebra*, Corollary 4.2.3.5).

## Main results

* `InfinityCat.IsEquivalence.exists_cone_filler_over`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {M A N L : SSet.{u}} {r : M ⟶ A}

/-- **Cones over a projection extend** when the second component of the first one is a colimit
cocone. -/
theorem IsEquivalence.exists_cone_filler_over {F : M ⟶ N} [InnerFibration r] [Quasicategory A]
    [Quasicategory N] (h : IsEquivalence (lift r F)) {n : ℕ} (a : L ⊗ Δ[n + 1] ⟶ M)
    (v : Δ[n + 1] ⟶ A) (G : (L ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ M)
    (e : (∂Δ[n + 1] : SSet.{u}) ⟶ M) (hav : a ≫ r = snd L _ ≫ v)
    (hev : e ≫ r = ∂Δ[n + 1].ι ≫ v)
    (hGv : G ≫ r = fst _ _ ≫ snd L _ ≫ ∂Δ[n + 1].ι ≫ v)
    (h₀ : ι₀ ≫ G = L ◁ ∂Δ[n + 1].ι ≫ a) (h₁ : ι₁ ≫ G = snd _ _ ≫ e)
    (hx : IsColimitCocone ((lift (𝟙 L) (SSet.const (boundaryVertex n 0)) ▷ Δ[1]) ≫ G ≫ F)
      (F.app _ (e.app _ (boundaryVertex n 0)))) :
    ∃ (l : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ M) (w : Δ[n + 1] ⟶ M),
      (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ l = G ∧ ∂Δ[n + 1].ι ≫ w = e ∧ ι₀ ≫ l = a ∧
        ι₁ ≫ l = snd _ _ ≫ w ∧ w ≫ r = v ∧ l ≫ r = fst _ _ ≫ snd L _ ≫ v := by
  have := h.1
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  -- the cones filled in `N`
  obtain ⟨FN, wN, hFNG, hwNe, hFN₀, hFN₁⟩ := exists_cone_extension (a ≫ F) (G ≫ F) (e ≫ F)
    (by rw [reassoc_of% h₀]) (by rw [reassoc_of% h₁]) hx
  obtain ⟨J, u', c, hu₀, hu₁, hc₀, hc₁, hu, hur⟩ := h.exists_inverse_over
  -- the homotopies that lead to the inverse
  let hom {X : SSet.{u}} (f : X ⟶ M) : Δ[1] ⊗ X ⟶ M := lift (snd _ _ ≫ f) (fst _ _) ≫ u'
  let base {X : SSet.{u}} (g : X ⟶ A ⊗ N) : Δ[1] ⊗ X ⟶ A :=
    lift (snd _ _ ≫ g) (fst _ _) ≫ c ≫ fst A N
  have hom₀ : ∀ {X : SSet.{u}} (f : X ⟶ M) d (x : X.obj d),
      (hom f).app d (endSimplex d 0, x) = f.app d x := fun f d x =>
    congrArg (fun φ : M ⟶ M => φ.app d (f.app d x)) hu₀
  have hom₁ : ∀ {X : SSet.{u}} (f : X ⟶ M) d (x : X.obj d),
      (hom f).app d (endSimplex d 1, x) = (f ≫ lift r F ≫ J).app d x := fun f d x =>
    congrArg (fun φ : M ⟶ M => φ.app d (f.app d x)) hu₁
  have base₀ : ∀ {X : SSet.{u}} (g : X ⟶ A ⊗ N) d (x : X.obj d),
      (base g).app d (endSimplex d 0, x) = (g.app d x).1 := fun g d x =>
    congrArg (fun φ : A ⊗ N ⟶ A ⊗ N => (φ.app d (g.app d x)).1) hc₀
  have base₁ : ∀ {X : SSet.{u}} (g : X ⟶ A ⊗ N) d (x : X.obj d),
      (base g).app d (endSimplex d 1, x) = r.app d ((g ≫ J).app d x) := fun g d x =>
    congrArg (fun φ : A ⊗ N ⟶ A ⊗ N => (φ.app d (g.app d x)).1) hc₁
  have homr : ∀ {X : SSet.{u}} (f : X ⟶ M) d t (x : X.obj d),
      r.app d ((hom f).app d (t, x)) = (base (f ≫ lift r F)).app d (t, x) := fun f d t x =>
    congrArg (fun φ : M ⊗ Δ[1] ⟶ A => φ.app d (f.app d x, t)) hur
  have hominv : ∀ {X : SSet.{u}} (f : X ⟶ M) (k : X _⦋0⦌),
      Nonempty (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ hom f))).InvStruct :=
    fun f k => by
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hu (f.app _ k))
      refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
      rw [← Category.assoc (lift (𝟙 Δ[1]) _)]
      refine congrArg (· ≫ u') ?_
      rw [comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
  have hY : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  -- the apexes
  let gA : Δ[n + 1] ⟶ A ⊗ N := lift v wN
  have hgA : e ≫ lift r F = ∂Δ[n + 1].ι ≫ gA := by rw [comp_lift, comp_lift, hev, hwNe]
  obtain ⟨W, hWe, hW₁, hWr⟩ := exists_lift_homotopy_one (p := r) (∂Δ[n + 1] : Subcomplex.{u} _)
    hY (hom e) (gA ≫ J) (base gA)
    (by
      ext d y
      exact (hom₁ e d y).trans
        (congrArg (fun φ : Y ⟶ A ⊗ N => J.app d (φ.app d y)) hgA))
    (by
      ext d ⟨t, y⟩
      exact (homr e d t y).trans
        (congrArg (fun φ : Y ⟶ A ⊗ N => (c ≫ fst A N).app d (φ.app d y, t)) hgA))
    (by
      ext d y
      exact (base₁ gA d y).symm)
    (fun m b _ _ => hominv e _)
  -- the cones
  let T : (L ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd L Δ[n + 1])
  let ε : (T : SSet.{u}) ⟶ L ⊗ Y := lift (T.ι ≫ fst _ _)
    (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hW : ∀ d t (y : Y.obj d), W.app d (t, y.1) = (hom e).app d (t, y) := fun d t y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ M => φ.app d (t, y)) hWe
  have hG₀ : ∀ d l (y : Y.obj d), G.app d ((l, y), endSimplex d 0) = a.app d (l, y.1) :=
    fun d l y => congrArg (fun φ : L ⊗ Y ⟶ M => φ.app d (l, y)) h₀
  have hG₁ : ∀ d l (y : Y.obj d), G.app d ((l, y), endSimplex d 1) = e.app d y :=
    fun d l y => congrArg (fun φ : L ⊗ Y ⟶ M => φ.app d (l, y)) h₁
  obtain ⟨k, hk₀, hk₁, hkT⟩ := exists_homotopyOnEnds T (Δ[1] ◁ (ε ▷ Δ[1]) ≫ hom G) (hom a)
    (Δ[1] ◁ snd L Δ[n + 1] ≫ W)
    (fun d t b => congrArg (fun x => u'.app d (x, t)) (hG₀ d _ _))
    (fun d t b => (congrArg (fun x => u'.app d (x, t)) (hG₁ d _ _)).trans
      (hW d t ⟨b.1.2, b.2⟩).symm)
  let gC : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ A ⊗ N := lift (fst _ _ ≫ snd L _ ≫ v) FN
  have hgC : ∀ d l (q : Y.obj d) t, (G ≫ lift r F).app d ((l, q), t) = gC.app d ((l, q.1), t) :=
    fun d l q t => Prod.ext (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ A => φ.app d ((l, q), t)) hGv)
      (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ N => φ.app d ((l, q), t)) hFNG).symm
  have hga : ∀ d l q, (a ≫ lift r F).app d (l, q) = gC.app d ((l, q), endSimplex d 0) :=
    fun d l q => Prod.ext (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ A => φ.app d (l, q)) hav)
      (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ N => φ.app d (l, q)) hFN₀).symm
  have hgw : ∀ d l q, gA.app d q = gC.app d ((l, q), endSimplex d 1) :=
    fun d l q => Prod.ext rfl
      (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ N => φ.app d (l, q)) hFN₁).symm
  have hcases : ∀ {d} (y : (cylinderRim T : SSet.{u}).obj d),
      (∃ (b : (L ⊗ Δ[n + 1] : SSet.{u}).obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim T d b i⟩) ∨
        ∃ (b : (T : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, t), mem_cylinderRim T b.2 t⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  have hkinv : ∀ y : ((L ⊗ Δ[n + 1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, Nonempty (Edge.mk'
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := (cylinderRim T : SSet.{u}))
        ⟨y, mem_cylinderRim_zero T y⟩) ≫ k))).InvStruct := by
    rintro ⟨⟨l, q⟩, t⟩
    obtain ⟨I⟩ := hominv G ((l, (⟨q, hY q⟩ : Y _⦋0⦌)), t)
    refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
    ext d s
    exact (hkT d s ⟨(L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op l,
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op q),
        ((∂Δ[n + 1] : Subcomplex.{u} _).map _ (hY q) :)⟩ _).symm
  obtain ⟨Ψ, hΨk, -, hΨr⟩ := exists_lift_homotopy_one (p := r) (cylinderRim T)
    (mem_cylinderRim_zero T) k (gC ≫ J) (base gC)
    (by
      ext d y
      rcases hcases y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, t, rfl⟩
      · fin_cases i
        · exact (hk₀ d _ _).trans ((hom₁ a d (l, q)).trans (congrArg (J.app d) (hga d l q)))
        · exact (hk₁ d _ _).trans
            ((congrArg (fun φ : Δ[n + 1] ⟶ M => φ.app d q) hW₁).trans
              (congrArg (J.app d) (hgw d l q)))
      · exact (hkT d _ _ t).trans ((hom₁ G d ((l, ⟨q, hq⟩), t)).trans
          (congrArg (J.app d) (hgC d l ⟨q, hq⟩ t))))
    (by
      ext d ⟨s, y⟩
      rcases hcases y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, t, rfl⟩
      · fin_cases i
        · exact (congrArg (r.app d) (hk₀ d s _)).trans ((homr a d s (l, q)).trans
            (congrArg (fun x => (c ≫ fst A N).app d (x, s)) (hga d l q)))
        · exact (congrArg (r.app d) (hk₁ d s _)).trans
            ((congrArg (fun φ : Δ[1] ⊗ Δ[n + 1] ⟶ A => φ.app d (s, q)) hWr).trans
              (congrArg (fun x => (c ≫ fst A N).app d (x, s)) (hgw d l q)))
      · exact (congrArg (r.app d) (hkT d s _ t)).trans ((homr G d s ((l, ⟨q, hq⟩), t)).trans
          (congrArg (fun x => (c ≫ fst A N).app d (x, s)) (hgC d l ⟨q, hq⟩ t))))
    (by
      ext d y
      exact (base₁ gC d y).symm)
    (fun m b _ _ => hkinv _)
  have hΨ : ∀ d s (y : (cylinderRim T : SSet.{u}).obj d), Ψ.app d (s, y.1) = k.app d (s, y) :=
    fun d s y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim T : SSet.{u}) ⟶ M => φ.app d (s, y)) hΨk
  let zero (K : SSet.{u}) : K ⟶ Δ[1] ⊗ K :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  refine ⟨zero _ ≫ Ψ, zero _ ≫ W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext d ⟨⟨l, q⟩, t⟩
    exact (hΨ d _ ⟨_, mem_cylinderRim T (b := (l, q.1)) q.2 t⟩).trans
      ((hkT d _ ⟨(l, q.1), q.2⟩ t).trans (hom₀ G d ((l, q), t)))
  · ext d q
    exact (hW d _ q).trans (hom₀ e d q)
  · ext d ⟨l, q⟩
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 0⟩).trans
      ((hk₀ d _ _).trans (hom₀ a d (l, q)))
  · ext d ⟨l, q⟩
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 1⟩).trans (hk₁ d _ _)
  · ext d q
    exact (congrArg (fun φ : Δ[1] ⊗ Δ[n + 1] ⟶ A => φ.app d (endSimplex d 0, q)) hWr).trans
      (base₀ gA d q)
  · ext d y
    exact (congrArg (fun φ : Δ[1] ⊗ ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ⟶ A =>
      φ.app d (endSimplex d 0, y)) hΨr).trans (base₀ gC d y)

end InfinityCat
