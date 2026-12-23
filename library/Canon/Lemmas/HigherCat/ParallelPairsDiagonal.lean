import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.ParallelPairs
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# The diagonal of the parallel pairs

For a map `E : C ⟶ B` of simplicial sets, a point of `C` taken twice, with the constant
paths at its image, is a parallel pair: the diagonal `C ⟶ parallelPairs E`. A parallel pair
whose two points are one point `c` and whose two paths are one path lies in the path
component of the diagonal pair of `c`: the path shrinks towards its start, by the minimum
map of the interval, and no fibrancy is needed.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-- The two ends of a homotopy send a vertex to vertices in one path component. -/
theorem π₀_mk_app_ι₀_eq_ι₁ {K L : SSet.{u}} (H : K ⊗ Δ[1] ⟶ L) (k : K _⦋0⦌) :
    SSet.π₀.mk ((SSet.ι₀ ≫ H).app (op ⦋0⦌) k) = SSet.π₀.mk ((SSet.ι₁ ≫ H).app (op ⦋0⦌) k) := by
  have h : SSet.π₀.mk (X := K ⊗ Δ[1]) ((SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) k) =
      SSet.π₀.mk (X := K ⊗ Δ[1]) ((SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) k) :=
    π₀_mk_prod_eq
      (congrArg SSet.π₀.mk ((SSet.ι₀_app_fst k).trans (SSet.ι₁_app_fst k).symm))
      (Subsingleton.elim _ _)
  have e := congrArg (SSet.mapπ₀ H) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

/-- The pair of two families of constant paths is the family of constant paths at the
pairs. -/
theorem pathSpace.pair_const {P X Y : SSet.{u}} (x : P ⟶ X) (y : P ⟶ Y) :
    pathSpace.pair (x ≫ pathSpace.const X) (y ≫ pathSpace.const Y) =
      lift x y ≫ pathSpace.const (X ⊗ Y) := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.pair, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, pathSpace.const,
    pathSpace.const, pathSpace.const, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext : 1 <;> simp

/-- The diagonal of the parallel pairs of `E : C ⟶ B`: a point `c` of `C` goes to the pair of
`c` and `c`, with the constant paths at `E c`. -/
noncomputable def parallelPairs.diagonal {C B : SSet.{u}} (E : C ⟶ B) : C ⟶ parallelPairs E :=
  hoPullback.lift (a := lift (𝟙 C) (𝟙 C)) (b := E) (f := E ⊗ₘ E) (g := lift (𝟙 B) (𝟙 B))
    (by ext : 1 <;> simp)

/-- A family of parallel pairs whose two points are one point and whose two paths are one
path is homotopic to the family of the diagonal pairs of these points: on vertices, the
two lie in one path component. -/
theorem parallelPairs.π₀_mk_mk_pair_self {K C B : SSet.{u}} (E : C ⟶ B) (a : K ⟶ C)
    (b : K ⟶ B) (q : K ⟶ pathSpace B)
    (h₀ : lift a a ≫ (E ⊗ₘ E) = pathSpace.pair q q ≫ pathSpace.ev (B ⊗ B) 0)
    (h₁ : b ≫ lift (𝟙 B) (𝟙 B) = pathSpace.pair q q ≫ pathSpace.ev (B ⊗ B) 1) (k : K _⦋0⦌) :
    SSet.π₀.mk ((hoPullback.mk (lift a a) b (pathSpace.pair q q) h₀ h₁).app (op ⦋0⦌) k) =
      SSet.π₀.mk ((parallelPairs.diagonal E).app (op ⦋0⦌) (a.app (op ⦋0⦌) k)) := by
  have hq₀ : a ≫ E = q ≫ pathSpace.ev B 0 := by
    have := congrArg (· ≫ fst B B) h₀
    simpa [pathSpace.pair_ev] using this
  have hq₁ : b = q ≫ pathSpace.ev B 1 := by
    have := congrArg (· ≫ fst B B) h₁
    simpa [pathSpace.pair_ev] using this
  obtain ⟨c, hcd⟩ : ∃ c : K ⊗ Δ[1] ⟶ pathSpace B,
      c = (q ▷ Δ[1]) ≫ pathSpace.contraction B := ⟨_, rfl⟩
  have hc₀ : c ≫ pathSpace.ev B 0 = fst K Δ[1] ≫ a ≫ E := by
    rw [hcd, Category.assoc, pathSpace.contraction_ev_zero, whiskerRight_fst_assoc, hq₀]
  have hι₁ : (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ c = q := by
    have h : (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (q ▷ Δ[1]) = q ≫ SSet.ι₁ := by
      ext : 1 <;> simp
    rw [hcd, reassoc_of% h, pathSpace.ι₁_contraction, Category.comp_id]
  have hι₀ : (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ c = (a ≫ E) ≫ pathSpace.const B := by
    have h : (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (q ▷ Δ[1]) = q ≫ SSet.ι₀ := by
      ext : 1 <;> simp
    rw [hcd, reassoc_of% h, pathSpace.ι₀_contraction, ← Category.assoc, ← hq₀]
  have w₀ : (fst K Δ[1] ≫ lift a a) ≫ (E ⊗ₘ E) =
      pathSpace.pair c c ≫ pathSpace.ev (B ⊗ B) 0 := by
    rw [pathSpace.pair_ev, hc₀]
    ext : 1 <;> simp
  have w₁ : (c ≫ pathSpace.ev B 1) ≫ lift (𝟙 B) (𝟙 B) =
      pathSpace.pair c c ≫ pathSpace.ev (B ⊗ B) 1 := by
    rw [pathSpace.pair_ev]
    ext : 1 <;> simp
  obtain ⟨H, hH⟩ : ∃ H : K ⊗ Δ[1] ⟶ hoPullback (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B)),
      H = hoPullback.mk (fst K Δ[1] ≫ lift a a) (c ≫ pathSpace.ev B 1) (pathSpace.pair c c)
        w₀ w₁ := ⟨_, rfl⟩
  have e₁ : SSet.ι₁ ≫ H = hoPullback.mk (lift a a) b (pathSpace.pair q q) h₀ h₁ := by
    apply hoPullback.hom_ext
    · rw [hH, Category.assoc, hoPullback.mk_fst, hoPullback.mk_fst, SSet.ι₁_fst_assoc]
    · rw [hH, Category.assoc, hoPullback.mk_snd, hoPullback.mk_snd, reassoc_of% hι₁, hq₁]
    · rw [hH, Category.assoc, hoPullback.mk_path, hoPullback.mk_path, pathSpace.comp_pair,
        hι₁]
  have wd : lift (𝟙 C) (𝟙 C) ≫ (E ⊗ₘ E) = E ≫ lift (𝟙 B) (𝟙 B) := by
    ext : 1 <;> simp
  have e₀ : SSet.ι₀ ≫ H = a ≫ hoPullback.lift wd := by
    apply hoPullback.hom_ext
    · rw [hH, Category.assoc, hoPullback.mk_fst, Category.assoc, hoPullback.lift_fst,
        SSet.ι₀_fst_assoc]
      ext : 1 <;> simp
    · rw [hH, Category.assoc, hoPullback.mk_snd, Category.assoc, hoPullback.lift_snd,
        reassoc_of% hι₀, pathSpace.const_ev, Category.comp_id]
    · rw [hH, Category.assoc, hoPullback.mk_path, Category.assoc, hoPullback.lift_path,
        pathSpace.comp_pair, hι₀, pathSpace.pair_const]
      simp only [← Category.assoc]
      congr 1
  have h := π₀_mk_app_ι₀_eq_ι₁ H k
  rw [e₀, e₁] at h
  exact h.symm

/-- A parallel pair whose two points are one point `a` and whose two paths are one path lies
in the path component of the diagonal pair of `a`. -/
theorem parallelPairs.π₀_mk_yonedaEquiv_mk_pair_self {C B : SSet.{u}} (E : C ⟶ B)
    (a : Δ[0] ⟶ C) (b : Δ[0] ⟶ B) (q : Δ[0] ⟶ pathSpace B)
    (h₀ : lift a a ≫ (E ⊗ₘ E) = pathSpace.pair q q ≫ pathSpace.ev (B ⊗ B) 0)
    (h₁ : b ≫ lift (𝟙 B) (𝟙 B) = pathSpace.pair q q ≫ pathSpace.ev (B ⊗ B) 1) :
    SSet.π₀.mk (X := parallelPairs E)
        (SSet.yonedaEquiv (hoPullback.mk (lift a a) b (pathSpace.pair q q) h₀ h₁)) =
      SSet.π₀.mk ((parallelPairs.diagonal E).app (op ⦋0⦌) (SSet.yonedaEquiv a)) := by
  have e : ∀ {L : SSet.{u}} (ψ : Δ[0] ⟶ L),
      SSet.yonedaEquiv ψ = ψ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
    fun ψ => (congrArg SSet.yonedaEquiv (Category.id_comp ψ).symm).trans
      (SSet.yonedaEquiv_comp _ _)
  exact (congrArg (SSet.π₀.mk (X := parallelPairs E))
      (e (hoPullback.mk (lift a a) b (pathSpace.pair q q) h₀ h₁))).trans
    ((parallelPairs.π₀_mk_mk_pair_self E a b q h₀ h₁ _).trans
      (congrArg (fun v => SSet.π₀.mk ((parallelPairs.diagonal E).app (op ⦋0⦌) v)) (e a).symm))

/-- The base point of the parallel pair of two points of one homotopy fibre is the point of
`B` over which the fibre lies. -/
theorem parallelPairs.ofFibre_snd {C B : SSet.{u}} (E : C ⟶ B) (g : Δ[0] ⟶ B) :
    parallelPairs.ofFibre E g ≫ hoPullback.snd (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B)) =
      fst _ _ ≫ hoPullback.snd E g ≫ g :=
  hoPullback.mk_snd _ _ _ _ _

/-- The paths of the parallel pair of two points of one homotopy fibre are the paths of the
two points. -/
theorem parallelPairs.ofFibre_path {C B : SSet.{u}} (E : C ⟶ B) (g : Δ[0] ⟶ B) :
    parallelPairs.ofFibre E g ≫ hoPullback.path (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B)) =
      pathSpace.pair (fst _ _ ≫ hoPullback.path E g) (snd _ _ ≫ hoPullback.path E g) :=
  hoPullback.mk_path _ _ _ _ _

/-- Two points of one homotopy fibre that are one point `m` form a parallel pair in the
path component of the diagonal pair of the point of the total space under `m`. -/
theorem parallelPairs.π₀_mk_ofFibre_self {C B : SSet.{u}} (E : C ⟶ B) (g : Δ[0] ⟶ B)
    (m : (hoPullback E g) _⦋0⦌) :
    SSet.π₀.mk ((parallelPairs.ofFibre E g).app (op ⦋0⦌) (m, m)) =
      SSet.π₀.mk ((parallelPairs.diagonal E).app (op ⦋0⦌)
        ((hoPullback.fst E g).app (op ⦋0⦌) m)) := by
  have h₀ : lift (hoPullback.fst E g) (hoPullback.fst E g) ≫ (E ⊗ₘ E) =
      pathSpace.pair (hoPullback.path E g) (hoPullback.path E g) ≫
        pathSpace.ev (B ⊗ B) 0 := by
    rw [pathSpace.pair_ev, ← hoPullback.condition₀]
    ext : 1 <;> simp
  have h₁ : (hoPullback.snd E g ≫ g) ≫ lift (𝟙 B) (𝟙 B) =
      pathSpace.pair (hoPullback.path E g) (hoPullback.path E g) ≫
        pathSpace.ev (B ⊗ B) 1 := by
    rw [pathSpace.pair_ev, ← hoPullback.condition₁]
    ext : 1 <;> simp
  have e : (lift (𝟙 (hoPullback E g)) (𝟙 (hoPullback E g)) ≫ parallelPairs.ofFibre E g :
        hoPullback E g ⟶ hoPullback (E ⊗ₘ E) (lift (𝟙 B) (𝟙 B))) =
      hoPullback.mk (lift (hoPullback.fst E g) (hoPullback.fst E g)) (hoPullback.snd E g ≫ g)
        (pathSpace.pair (hoPullback.path E g) (hoPullback.path E g)) h₀ h₁ := by
    apply hoPullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (fun t => lift (𝟙 (hoPullback E g))
        (𝟙 (hoPullback E g)) ≫ t) (parallelPairs.ofFibre_fst E g)).trans
        (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm))
      ext : 1 <;> simp
    · refine (Category.assoc _ _ _).trans ((congrArg (fun t => lift (𝟙 (hoPullback E g))
        (𝟙 (hoPullback E g)) ≫ t) (parallelPairs.ofFibre_snd E g)).trans
        (Eq.trans ?_ (hoPullback.mk_snd _ _ _ _ _).symm))
      rw [lift_fst_assoc, Category.id_comp]
    · refine (Category.assoc _ _ _).trans ((congrArg (fun t => lift (𝟙 (hoPullback E g))
        (𝟙 (hoPullback E g)) ≫ t) (parallelPairs.ofFibre_path E g)).trans
        (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm))
      rw [pathSpace.comp_pair, lift_fst_assoc, lift_snd_assoc, Category.id_comp]
  have h := parallelPairs.π₀_mk_mk_pair_self E (hoPullback.fst E g) (hoPullback.snd E g ≫ g)
    (hoPullback.path E g) h₀ h₁ m
  rw [← e] at h
  exact h

variable {D : Type} [SmallCategory D]

/-- The parallel pair of the values of a homotopy coherent natural transformation `φ` at one
vertex `x` taken twice lies in the path component of the diagonal pair of the value of `φ`
at `x`. -/
theorem coherentNat.π₀_mk_parallelPair_self {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f₀ f₁ : d ⟶ d') (E : G.obj d ⟶ G.obj d' ⊗ G.obj d')
    (hE : E = lift (G.map f₀) (G.map f₁)) (x : F.obj d _⦋0⦌)
    (h₀ : (F.map f₀).app _ x = (F.map f₀).app _ x)
    (h₁ : (F.map f₁).app _ x = (F.map f₁).app _ x) :
    SSet.π₀.mk (coherentNat.parallelPair φ f₀ f₁ E hE x x h₀ h₁) =
      SSet.π₀.mk ((parallelPairs.diagonal E).app (op ⦋0⦌)
        ((coherentNat.evalAt d x).app (op ⦋0⦌) φ)) :=
  parallelPairs.π₀_mk_yonedaEquiv_mk_pair_self E (φ.1.evalAt d x) _ _ _ _

/-- A homotopy coherent natural transformation commutes with an arrow up to a path: the
value of `φ` at the image of `x` under `F(f)` lies in the path component of the image under
`G(f)` of the value of `φ` at `x`. -/
theorem coherentNat.π₀_mk_evalAt_map {F G : D ⥤ SSet.{u}} (φ : coherentNat F G _⦋0⦌)
    {d d' : D} (f : d ⟶ d') (x : F.obj d _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt d' ((F.map f).app _ x)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((G.map f).app (op ⦋0⦌) ((coherentNat.evalAt d x).app (op ⦋0⦌) φ)) := by
  have e : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      (coherentNat.edge φ f x).app (op ⦋0⦌) v =
        SSet.yonedaEquiv (SSet.const v ≫ coherentNat.edge φ f x) := fun v =>
    ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg ((coherentNat.edge φ f x).app (op ⦋0⦌)) (SSet.yonedaEquiv_const v))).symm
  have h := congrArg (SSet.mapπ₀ (coherentNat.edge φ f x))
    (Subsingleton.elim (SSet.π₀.mk (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1))
      (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0)))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e, coherentNat.const_one_comp_edge,
    coherentNat.const_zero_comp_edge, SSet.yonedaEquiv_comp] at h
  exact h

end HigherCat
