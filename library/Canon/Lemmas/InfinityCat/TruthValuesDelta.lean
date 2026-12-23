import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.TruthValuesTensor

/-!
# Underlying monoidal infinity-categories of the truth values

The underlying monoidal infinity-categories of the truth values with `n` compatible tensor
products are monoidal infinity-categories whose underlying infinity-category is the poset of
truth values and whose tensor product is disjunction, and they have good relative tensor
products.

## Main results

* `PropFam.isPullback_comp_incl`: a pullback along the inclusion of the `k`-th axis is the
  pullback along the cut functor restricted to the `k`-th axis;
  `PropFam.isDeltaMonoidal_of_isPullback_incl`.
* `PropFam.fibreVal_of_isBinaryTensor`: a tensor product of two maps is their disjunction;
  `PropFam.exists_isBinaryTensor`: every pair of maps has a tensor product.
* `PropFam.hasGoodRelativeTensorProducts_of_isPullback`,
  `PropFam.hasGoodRelativeTensorProducts_of_isPullback_incl`: relative tensor products are
  good.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-! ### The inclusion of an axis -/

section Incl

variable (k : Fin n)

/-- In the coordinate `k`, the inclusion of the `k`-th axis uses the identity functor. -/
theorem inclFactor_self : inclFactor k k = 𝟭 SimplexCategory :=
  if_pos rfl

/-- In a coordinate other than `k`, the inclusion of the `k`-th axis uses the constant functor
at `[1]`. -/
theorem inclFactor_of_ne {j : Fin n} (h : j ≠ k) :
    inclFactor k j = (Functor.const SimplexCategory).obj ⦋1⦌ :=
  if_neg h

/-- In the coordinate `k`, the image of an object under the inclusion of the `k`-th axis has
the length of the object. -/
theorem len_inclFactor_self (a : SimplexCategory) : ((inclFactor k k).obj a).len = a.len := by
  rw [inclFactor_self]
  rfl

/-- In a coordinate other than `k`, the image of an object under the inclusion of the `k`-th
axis is `[1]`. -/
theorem len_inclFactor_of_ne {j : Fin n} (h : j ≠ k) (a : SimplexCategory) :
    ((inclFactor k j).obj a).len = 1 := by
  rw [inclFactor_of_ne k h]
  rfl

/-- The image of `[1]` under the inclusion of the `k`-th axis is `[1]` in every coordinate. -/
theorem len_inclFactor_one (j : Fin n) : ((inclFactor k j).obj ⦋1⦌).len = 1 := by
  by_cases h : j = k
  · subst h
    exact len_inclFactor_self j _
  · exact len_inclFactor_of_ne k h _

/-- In the coordinate `k`, the inclusion of the `k`-th axis does not change the values of a
morphism. -/
theorem val_inclFactor_map_self {a b : SimplexCategory} (g : a ⟶ b)
    (x : Fin (((inclFactor k k).obj a).len + 1)) :
    (((inclFactor k k).map g).toOrderHom x : ℕ) =
      g.toOrderHom ⟨x, by rw [← len_inclFactor_self k a]; exact x.2⟩ := by
  have key : ∀ (F : SimplexCategory ⥤ SimplexCategory) (hF : F = 𝟭 SimplexCategory)
      (x : Fin ((F.obj a).len + 1)) (hx : (x : ℕ) < a.len + 1),
      ((F.map g).toOrderHom x : ℕ) = g.toOrderHom ⟨x, hx⟩ := by
    intro F hF x hx
    subst hF
    rfl
  exact key _ (inclFactor_self k) x _

/-- In a coordinate other than `k`, the inclusion of the `k`-th axis sends every morphism to
the identity of `[1]`. -/
theorem val_inclFactor_map_of_ne {j : Fin n} (h : j ≠ k) {a b : SimplexCategory} (g : a ⟶ b)
    (x : Fin (((inclFactor k j).obj a).len + 1)) :
    (((inclFactor k j).map g).toOrderHom x : ℕ) = x := by
  have key : ∀ (F : SimplexCategory ⥤ SimplexCategory)
      (hF : F = (Functor.const SimplexCategory).obj ⦋1⦌) (x : Fin ((F.obj a).len + 1)),
      ((F.map g).toOrderHom x : ℕ) = x := by
    intro F hF x
    subst hF
    rfl
  exact key _ (inclFactor_of_ne k h) x

/-- The cell of the image of `X` under the inclusion of the `k`-th axis given by a cell of
`X`: it is this cell in the coordinate `k`, and the only cell of `[1]` in the other
coordinates. -/
def inclCell (X : DeltaN.{u} 1) (i : Fin (X.shape 0).len) : Cell ((incl.{u} k).obj X).shape :=
  fun j => if h : j = k then ⟨i, by subst h; exact (len_inclFactor_self j _).symm ▸ i.2⟩
    else ⟨0, by rw [show ((incl.{u} k).obj X).shape j = (inclFactor k j).obj (X.shape 0) from rfl,
      len_inclFactor_of_ne k h]; exact Nat.one_pos⟩

/-- In the coordinate `k`, the cell of the image of `X` given by a cell `i` of `X` is `i`. -/
theorem inclCell_val_self (X : DeltaN.{u} 1) (i : Fin (X.shape 0).len) :
    (inclCell k X i k : ℕ) = i := by
  rw [inclCell, dif_pos rfl]

/-- In a coordinate other than `k`, a cell of the image of `X` under the inclusion of the
`k`-th axis is the only cell of `[1]`. -/
theorem cell_val_of_ne (X : DeltaN.{u} 1) (c : Cell ((incl.{u} k).obj X).shape) {j : Fin n}
    (h : j ≠ k) : (c j : ℕ) = 0 := by
  have : (c j : ℕ) < 1 := lt_of_lt_of_eq (c j).2 (len_inclFactor_of_ne k h (X.shape 0))
  omega

/-- In the coordinate `k`, a cell of the image of `X` under the inclusion of the `k`-th axis
is a cell of `X`. -/
theorem cell_val_self_lt (X : DeltaN.{u} 1) (c : Cell ((incl.{u} k).obj X).shape) :
    (c k : ℕ) < (X.shape 0).len :=
  lt_of_lt_of_eq (c k).2 (len_inclFactor_self k (X.shape 0))

/-- A cell of the image of `X` under the inclusion of the `k`-th axis is determined by its
coordinate `k`. -/
theorem cell_ext_of_val_self (X : DeltaN.{u} 1) {c c' : Cell ((incl.{u} k).obj X).shape}
    (h : (c k : ℕ) = c' k) : c = c' := by
  funext j
  by_cases hj : j = k
  · subst hj
    exact Fin.ext h
  · exact Fin.ext ((cell_val_of_ne k X c hj).trans (cell_val_of_ne k X c' hj).symm)

/-- Every cell of the image of `X` under the inclusion of the `k`-th axis is given by a cell
of `X`. -/
theorem inclCell_surjective (X : DeltaN.{u} 1) (c : Cell ((incl.{u} k).obj X).shape) :
    ∃ i, inclCell k X i = c :=
  ⟨⟨c k, cell_val_self_lt k X c⟩, cell_ext_of_val_self k X (inclCell_val_self k X _)⟩

/-- The cut functor of `Δⁿ`, on the image of a morphism `g` of `Δ` under the inclusion of the
`k`-th axis, keeps the cell given by a cell `i` of the target exactly when the cut functor of
`Δ` keeps `i`: when some cell `d` of the source has `g d ≤ i` and `i + 1 ≤ g (d + 1)`. -/
theorem cut_map_incl_isSome_iff {X Y : DeltaN.{u} 1} (g : X ⟶ Y) (i : Fin (Y.shape 0).len) :
    ((cut n).map ((incl.{u} k).map g).op (cellEquiv _ (inclCell k Y i))).isSome ↔
      ∃ d : Fin (X.shape 0).len, (g 0).toOrderHom d.castSucc ≤ i.castSucc ∧
        i.succ ≤ (g 0).toOrderHom d.succ := by
  rw [cut_map_isSome_iff]
  have hk : ∀ (d : Fin (X.shape 0).len),
      (((incl.{u} k).map g k).toOrderHom (inclCell k X d k).castSucc ≤
          (inclCell k Y i k).castSucc ∧
        (inclCell k Y i k).succ ≤ ((incl.{u} k).map g k).toOrderHom (inclCell k X d k).succ) ↔
      ((g 0).toOrderHom d.castSucc ≤ i.castSucc ∧ i.succ ≤ (g 0).toOrderHom d.succ) := by
    intro d
    have h1 : (((inclFactor k k).map (g 0)).toOrderHom (inclCell k X d k).castSucc : ℕ) =
        (g 0).toOrderHom d.castSucc :=
      (val_inclFactor_map_self k (g 0) (inclCell k X d k).castSucc).trans
        (congrArg (fun x : Fin ((X.shape 0).len + 1) => ((g 0).toOrderHom x : ℕ))
          (Fin.ext (inclCell_val_self k X d)))
    have h2 : (((inclFactor k k).map (g 0)).toOrderHom (inclCell k X d k).succ : ℕ) =
        (g 0).toOrderHom d.succ :=
      (val_inclFactor_map_self k (g 0) (inclCell k X d k).succ).trans
        (congrArg (fun x : Fin ((X.shape 0).len + 1) => ((g 0).toOrderHom x : ℕ))
          (Fin.ext (congrArg (· + 1) (inclCell_val_self k X d))))
    have h3 : ((inclCell k Y i k).castSucc : ℕ) = i := inclCell_val_self k Y i
    have h4 : ((inclCell k Y i k).succ : ℕ) = i + 1 :=
      congrArg (· + 1) (inclCell_val_self k Y i)
    have h5 : (i.castSucc : ℕ) = i := rfl
    have h6 : (i.succ : ℕ) = i + 1 := rfl
    constructor
    · rintro ⟨ha, hb⟩
      have ha' := Fin.le_def.1 ha
      have hb' := Fin.le_def.1 hb
      refine ⟨Fin.le_def.2 ?_, Fin.le_def.2 ?_⟩
      · exact (h1.symm.trans_le ha').trans (h3.trans h5.symm).le
      · exact ((h6.trans h4.symm).le.trans hb').trans h2.le
    · rintro ⟨ha, hb⟩
      have ha' := Fin.le_def.1 ha
      have hb' := Fin.le_def.1 hb
      refine ⟨Fin.le_def.2 ?_, Fin.le_def.2 ?_⟩
      · exact (h1.trans_le ha').trans (h5.trans h3.symm).le
      · exact ((h4.trans h6.symm).le.trans hb').trans h2.symm.le
  constructor
  · rintro ⟨d', hd'⟩
    obtain ⟨d, rfl⟩ := inclCell_surjective k X d'
    exact ⟨d, (hk d).1 (hd' k)⟩
  · rintro ⟨d, hd⟩
    refine ⟨inclCell k X d, fun j => ?_⟩
    by_cases hj : j = k
    · subst hj
      exact (hk d).2 hd
    · have h1 := val_inclFactor_map_of_ne k hj (g 0) (inclCell k X d j).castSucc
      have h2 := val_inclFactor_map_of_ne k hj (g 0) (inclCell k X d j).succ
      have h3 : ((inclCell k X d j).castSucc : ℕ) = 0 := cell_val_of_ne k X (inclCell k X d) hj
      have h4 : ((inclCell k X d j).succ : ℕ) = 0 + 1 :=
        congrArg (· + 1) (cell_val_of_ne k X (inclCell k X d) hj)
      have h5 : ((inclCell k Y i j).castSucc : ℕ) = 0 := cell_val_of_ne k Y (inclCell k Y i) hj
      have h6 : ((inclCell k Y i j).succ : ℕ) = 0 + 1 :=
        congrArg (· + 1) (cell_val_of_ne k Y (inclCell k Y i) hj)
      exact ⟨Fin.le_def.2 ((h1.trans h3).le.trans h5.symm.le),
        Fin.le_def.2 (h6.le.trans (h2.trans h4).symm.le)⟩

end Incl

end DeltaN

namespace PropFam

section Good

variable {Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u}} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}}
  {p : C ⟶ NDelta.{u} 1}

/-- In a pullback of the truth values along the nerve of a functor `Φ` from the opposite of `Δ`
that sends the two cells of `[2]` to the maps keeping one point each and the active morphism
`[1] ⟶ [2]` to a map keeping both points, a tensor product of two maps takes, on truth values,
the disjunction of the values of the two maps. -/
theorem fibreVal_of_isBinaryTensor (sq : IsPullback t p proj.{u} (baseMap Φ))
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{u} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) a).isSome)
    (hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
      fun _ => True)
    {A B G : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hG : IsBinaryTensor p A B G) (z : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    fibreVal t (op (DeltaN.corolla 1)) (G.app _ z) ↔
      fibreVal t (op (DeltaN.corolla 1)) (A.app _ z) ∨
        fibreVal t (op (DeltaN.corolla 1)) (B.app _ z) := by
  obtain ⟨F, T, L, hF, hT, rfl, hA, hB⟩ := hG
  exact fibreVal_of_tensorData sq he hm hthin hF hT hA hB z

/-- In a pullback of the truth values along the nerve of a functor `Φ` from the opposite of `Δ`
that sends `[1]` to `⟨1⟩` and the two cells of `[2]` to the maps keeping one point each, every
pair of maps of the underlying infinity-category to itself has a tensor product. -/
theorem exists_isBinaryTensor (sq : IsPullback t p proj.{u} (baseMap Φ))
    (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (A B : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) :
    ∃ G, IsBinaryTensor p A B G := by
  obtain ⟨F, T, L, hF, hT, hA, hB⟩ := exists_tensorData sq h₀ he A B
  exact ⟨L ≫ T, F, T, L, hF, hT, rfl, hA ▸ areNaturallyEquivalent_refl _,
    hB ▸ areNaturallyEquivalent_refl _⟩

/-- A pullback of the truth values along the nerve of a functor `Φ` from the opposite of `Δ`
to pointed finite sets that is a monoidal infinity-category has good relative tensor products,
as soon as `Φ` sends `[1]` to `⟨1⟩`, the two cells of `[2]` to the maps keeping one point each
and the active morphism `[1] ⟶ [2]` to a map keeping both points: the underlying
infinity-category is the poset of truth values, every diagram has its disjunction as a
colimit, and tensoring with a truth value, which is disjunction with it, preserves the
colimits of non-empty diagrams. -/
theorem hasGoodRelativeTensorProducts_of_isPullback (sq : IsPullback t p proj.{u} (baseMap Φ))
    (hp : IsDeltaMonoidal 1 p) (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{u} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) a).isSome) :
    HasGoodRelativeTensorProducts p := by
  have hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
      fun _ => True := isThin_fibre sq (op (DeltaN.corolla 1)) h₀
  refine ⟨hp, fun A d G _ _ _ _ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ : ∃ x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌,
        fibreVal t (op (DeltaN.corolla 1)) x ↔
          ∃ k, fibreVal t (op (DeltaN.corolla 1)) (d.app _ k) :=
      ⟨fibreVertex sq (op (DeltaN.corolla 1))
        fun _ => ∃ k, fibreVal t (op (DeltaN.corolla 1)) (d.app _ k),
        (fibreVal_fibreVertex sq _ _).trans
          ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, h⟩⟩⟩
    obtain ⟨h, hh, hcol⟩ := (hthin.exists_isColimitCocone_iff d x).2 hx
    exact ⟨h, x, hh, hcol⟩
  · intro h x y T hh hcol hT
    obtain ⟨hx, hsup⟩ := (hthin.isColimitCocone_iff h x).1 hcol
    have hTval : ∀ z, fibreVal t (op (DeltaN.corolla 1)) (T.app _ z) ↔
        fibreVal t (op (DeltaN.corolla 1)) z ∨ fibreVal t (op (DeltaN.corolla 1)) y := by
      intro z
      have hc : fibreVal t (op (DeltaN.corolla 1))
          ((const y : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p).app _ z) ↔
          fibreVal t (op (DeltaN.corolla 1)) y :=
        iff_of_eq (congrArg (fibreVal t (op (DeltaN.corolla 1))) (const_app_vertex y z))
      rcases hT with hT | hT
      · exact (fibreVal_of_isBinaryTensor sq he hm hthin hT z).trans (or_congr Iff.rfl hc)
      · exact (fibreVal_of_isBinaryTensor sq he hm hthin hT z).trans
          ((or_congr hc Iff.rfl).trans or_comm)
    refine (hthin.isColimitCocone_iff (h ≫ T) (T.app _ x)).2 ⟨?_, fun hv => ?_⟩
    · rw [← Category.assoc, hx, const_comp]
    · rcases (hTval x).1 hv with hv | hv
      · obtain ⟨k, hk⟩ := hsup hv
        exact ⟨k, (hTval _).2 (Or.inl hk)⟩
      · exact ⟨NDelta.corolla 1, (hTval _).2 (Or.inr hv)⟩

end Good

/-! ### The underlying monoidal infinity-categories -/

section Underlying

variable {n : ℕ} {C D : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  {t' : D ⟶ C} {r : D ⟶ NDelta.{u} 1} {k : Fin n}

/-- A pullback, along the inclusion of the `k`-th axis, of a pullback of the truth values along
the nerve of the cut functor is the pullback of the truth values along the nerve of the cut
functor restricted to the `k`-th axis. -/
theorem isPullback_comp_incl (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))
    (sq' : IsPullback t' r p (NDelta.incl.{u} k)) :
    IsPullback (t' ≫ t) r proj.{u} (baseMap ((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n)) :=
  sq'.paste_horiz sq

/-- The cut functor restricted to the `k`-th axis sends `[1]` to `⟨1⟩`. -/
theorem card_cut_incl_corolla (k : Fin n) :
    (((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n).obj (op (DeltaN.corolla 1))).card = 1 := by
  change DeltaN.numCells ((DeltaN.incl.{u} k).obj (DeltaN.corolla 1)).shape = 1
  exact Finset.prod_eq_one fun j _ => DeltaN.len_inclFactor_one k j

/-- The cut functor restricted to the `k`-th axis sends `I` to the set of cells of `I`, and
the morphism of a cell to a map that keeps exactly this cell. -/
theorem exists_cellEquiv_cut_incl (k : Fin n) (I : Fin 1 → SimplexCategory) :
    ∃ e : DeltaN.Cell I ≃
        Fin (((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n).obj (op (DeltaN.of I))).card,
      ∀ c a, ((((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n).map (DeltaN.cellHom I c).op) a).isSome ↔
        a = e c := by
  have hinj : Function.Injective fun c : DeltaN.Cell I =>
      DeltaN.cellEquiv _ (DeltaN.inclCell k (DeltaN.of.{u} I) (c 0)) := by
    intro c c' h
    have h' := congrArg (fun x => (x k : ℕ)) ((DeltaN.cellEquiv _).injective h)
    simp only [DeltaN.inclCell_val_self] at h'
    funext j
    rw [Subsingleton.elim j 0]
    exact Fin.ext h'
  have hsurj : Function.Surjective fun c : DeltaN.Cell I =>
      DeltaN.cellEquiv _ (DeltaN.inclCell k (DeltaN.of.{u} I) (c 0)) := by
    intro a
    obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv _).surjective a
    obtain ⟨i, rfl⟩ := DeltaN.inclCell_surjective k (DeltaN.of.{u} I) c'
    exact ⟨fun j => ⟨i, by rw [Subsingleton.elim j 0]; exact i.2⟩, rfl⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun c a => ?_⟩
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv _).surjective a
  obtain ⟨i, rfl⟩ := DeltaN.inclCell_surjective k (DeltaN.of.{u} I) c'
  refine (DeltaN.cut_map_incl_isSome_iff k (DeltaN.cellHom.{u} I c) i).trans ?_
  have hd : ∀ d : Fin ((DeltaN.corolla.{u} 1).shape 0).len, d = (0 : Fin 1) :=
    fun d => Subsingleton.elim (α := Fin 1) _ _
  constructor
  · rintro ⟨d, h⟩
    rw [hd d] at h
    change (SimplexCategory.mkOfSucc (c 0)).toOrderHom 0 ≤ _ ∧
      _ ≤ (SimplexCategory.mkOfSucc (c 0)).toOrderHom 1 at h
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero,
      SimplexCategory.mkOfSucc_homToOrderHom_one, Fin.le_def, Fin.le_def, Fin.val_castSucc,
      Fin.val_castSucc, Fin.val_succ, Fin.val_succ] at h
    have hi : i = c 0 := Fin.ext (by omega)
    rw [hi]
    rfl
  · intro h
    have h' := congrArg (fun x => (x k : ℕ)) ((DeltaN.cellEquiv _).injective h)
    simp only [DeltaN.inclCell_val_self] at h'
    have hi : i = c 0 := Fin.ext h'
    rw [hi]
    refine ⟨(0 : Fin 1), ?_⟩
    change (SimplexCategory.mkOfSucc (c 0)).toOrderHom 0 ≤ _ ∧
      _ ≤ (SimplexCategory.mkOfSucc (c 0)).toOrderHom 1
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero,
      SimplexCategory.mkOfSucc_homToOrderHom_one]
    exact ⟨le_refl _, le_refl _⟩

/-- The cut functor restricted to the `k`-th axis sends the active morphism `[1] ⟶ [2]` to a
map that keeps both cells of `[2]`. -/
theorem cut_incl_mul_isSome (k : Fin n)
    (a : Fin (((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n).obj (op (DeltaN.of DeltaN.two))).card) :
    ((((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n).map (@Quiver.Hom.op (DeltaN.{u} 1) _
      (DeltaN.corolla 1) (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1)) a).isSome := by
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv _).surjective a
  obtain ⟨i, rfl⟩ := DeltaN.inclCell_surjective k (DeltaN.of.{u} DeltaN.two) c'
  refine (DeltaN.cut_map_incl_isSome_iff k (X := DeltaN.corolla 1) (Y := DeltaN.of DeltaN.two)
    (fun _ => SimplexCategory.δ 1) i).2 ⟨(0 : Fin 1), ?_⟩
  have key : ∀ i : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).castSucc ≤
      i.castSucc ∧ i.succ ≤ (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).succ := by
    decide
  exact key i

/-- A pullback along the inclusion of an axis of a pullback of the truth values along the nerve
of the cut functor is a monoidal infinity-category. -/
theorem isDeltaMonoidal_of_isPullback_incl (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))
    (sq' : IsPullback t' r p (NDelta.incl.{u} k)) : IsDeltaMonoidal 1 r :=
  isDeltaMonoidal_of_isPullback (isPullback_comp_incl sq sq') (card_cut_incl_corolla.{u} k)
    (exists_cellEquiv_cut_incl k)

/-- A pullback along the inclusion of an axis of a pullback of the truth values along the nerve
of the cut functor has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isPullback_incl
    (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))
    (sq' : IsPullback t' r p (NDelta.incl.{u} k)) : HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_isPullback (isPullback_comp_incl sq sq')
    (isDeltaMonoidal_of_isPullback_incl sq sq') (card_cut_incl_corolla.{u} k)
    (exists_cellEquiv_cut_incl k DeltaN.two) (cut_incl_mul_isSome k)

/-- The underlying infinity-category of a pullback along the inclusion of an axis of a pullback
of the truth values along the nerve of the cut functor is the poset of truth values. -/
theorem isThin_of_isPullback_incl (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))
    (sq' : IsPullback t' r p (NDelta.incl.{u} k)) :
    IsThin (deltaUnderlying 1 r : SSet.{u}) (fibreVal (t' ≫ t) (op (DeltaN.corolla 1)))
      fun _ => True :=
  isThin_fibre (isPullback_comp_incl sq sq') (op (DeltaN.corolla 1)) (card_cut_incl_corolla.{u} k)

/-- In a pullback along the inclusion of an axis of a pullback of the truth values along the
nerve of the cut functor, the tensor product is disjunction. -/
theorem fibreVal_of_isBinaryTensor_of_isPullback_incl
    (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))
    (sq' : IsPullback t' r p (NDelta.incl.{u} k))
    {A B G : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r}
    (hG : IsBinaryTensor r A B G) (z : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌) :
    fibreVal (t' ≫ t) (op (DeltaN.corolla 1)) (G.app _ z) ↔
      fibreVal (t' ≫ t) (op (DeltaN.corolla 1)) (A.app _ z) ∨
        fibreVal (t' ≫ t) (op (DeltaN.corolla 1)) (B.app _ z) :=
  fibreVal_of_isBinaryTensor (isPullback_comp_incl sq sq')
    (exists_cellEquiv_cut_incl k DeltaN.two) (cut_incl_mul_isSome k)
    (isThin_of_isPullback_incl sq sq') hG z

/-- In a pullback along the inclusion of an axis of a pullback of the truth values along the
nerve of the cut functor, every pair of maps of the underlying infinity-category to itself has
a tensor product. -/
theorem exists_isBinaryTensor_of_isPullback_incl
    (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))
    (sq' : IsPullback t' r p (NDelta.incl.{u} k))
    (A B : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r) :
    ∃ G, IsBinaryTensor r A B G :=
  exists_isBinaryTensor (isPullback_comp_incl sq sq') (card_cut_incl_corolla.{u} k)
    (exists_cellEquiv_cut_incl k DeltaN.two) A B

end Underlying

end PropFam

end InfinityCat
