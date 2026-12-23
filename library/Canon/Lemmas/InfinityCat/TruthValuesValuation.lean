/-
Maps to the truth values over pointed finite sets, given by valuations of vertices.
-/
import Canon.Lemmas.InfinityCat.TruthValues
import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Maps to the truth values as valuations

The nerve of finite families of propositions lies faithfully over pointed finite sets, so a map
to it over a given map `π : X ⟶ N(Fin_*)` is a valuation of the members of the vertices of `X`
that is monotone along edges.  Hence the maps from `K` to the truth values over a given map
form the nerve of a partial order: a map into that simplicial set is determined by the
valuations at its vertices, and pointwise inequalities give chains of maps.

## Main definitions and results

* `InfinityCat.PropFam.Sends`: a member goes to a member along a chain of pointed maps.
* `InfinityCat.PropFam.valuationMap`: the map of a monotone valuation.
* `InfinityCat.PropFam.valOf`, `InfinityCat.PropFam.hom_ext_valOf`: a map over `π` is its
  valuation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.PropFam

/-- Along a chain of pointed maps the `a`-th point of the `i`-th set goes to the `c`-th of the
`j`-th. -/
def Sends {n : ℕ} (T : ComposableArrows FinPtd.{u} n) (i j : Fin (n + 1)) (a c : ℕ) : Prop :=
  ∃ (ha : a < (T.obj i).card) (hc : c < (T.obj j).card) (hij : i ≤ j),
    T.map (homOfLE hij) ⟨a, ha⟩ = some ⟨c, hc⟩

theorem Sends.of_eq {n : ℕ} {T : ComposableArrows FinPtd.{u} n} {i j : Fin (n + 1)}
    (hij : i ≤ j) {a : Fin (T.obj i).card} {c : Fin (T.obj j).card}
    (h : T.map (homOfLE hij) a = some c) : Sends T i j a c :=
  ⟨a.2, c.2, hij, h⟩

variable {X : SSet.{u}} (π : X ⟶ NFin.{u})

/-- A valuation of the members of vertices is monotone when it passes along edges. -/
def IsMonotoneValuation (v : X _⦋0⦌ → ℕ → Prop) : Prop :=
  ∀ (e : X _⦋1⦌) (a c : ℕ), Sends (π.app _ e) 0 1 a c → v (X.δ 1 e) a → v (X.δ 0 e) c

variable {π}

theorem IsMonotoneValuation.vertex {v : X _⦋0⦌ → ℕ → Prop} (hv : IsMonotoneValuation π v)
    {n : SimplexCategory} (x : X.obj (op n)) {i j : Fin (n.len + 1)} {a c : ℕ}
    (h : Sends (π.app (op n) x) i j a c) :
    v (X.map (SimplexCategory.const ⦋0⦌ n i).op x) a →
      v (X.map (SimplexCategory.const ⦋0⦌ n j).op x) c := by
  induction n using SimplexCategory.rec with | _ m => ?_
  obtain ⟨ha, hc, hij, h⟩ := h
  let e := X.map (SimplexCategory.mkOfLe i j hij).op x
  have h1 : X.δ 1 e = X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x := by
    change X.map (SimplexCategory.δ 1).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe i j hij)]
    rfl
  have h0 : X.δ 0 e = X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x := by
    change X.map (SimplexCategory.δ 0).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe i j hij)]
    rfl
  have hT : π.app _ e = NFin.map (SimplexCategory.mkOfLe i j hij).op (π.app _ x) :=
    NatTrans.naturality_apply π _ x
  intro hva
  rw [← h1] at hva
  rw [← h0]
  refine hv e a c ?_ hva
  rw [hT]
  exact ⟨ha, hc, Fin.zero_le _, h⟩

variable (π) in
/-- The chain of families given by a valuation on the vertices of a simplex. -/
def valuationApp (v : X _⦋0⦌ → ℕ → Prop) (hv : IsMonotoneValuation π v) {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) : ComposableArrows PropFam.{u} n.unop.len where
  obj i := of fun a : Fin ((π.app n x).obj i).card =>
    v (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x) a
  map f := ⟨(π.app n x).map f, fun _ _ h ha =>
    hv.vertex x (Sends.of_eq (leOfHom f) h) ha⟩
  map_id i := Subtype.ext ((π.app n x).map_id i)
  map_comp f g := Subtype.ext ((π.app n x).map_comp f g)

/-- Two families with as many members, and the same members, are equal. -/
theorem of_eq_of {m k : ℕ} {p : Fin m → Prop} {q : Fin k → Prop} (h : m = k)
    (hpq : ∀ (a : ℕ) (ha : a < m) (ha' : a < k), p ⟨a, ha⟩ ↔ q ⟨a, ha'⟩) :
    of.{u} p = of q := by
  subst h
  rw [show p = q from funext fun a => propext (hpq a a.2 a.2)]

variable (π) in
/-- The map to families of propositions over `π` given by a monotone valuation. -/
def valuationMap (v : X _⦋0⦌ → ℕ → Prop) (hv : IsMonotoneValuation π v) :
    X ⟶ nerve PropFam.{u} where
  app n := ↾fun x => valuationApp π v hv x
  naturality n n' θ := by
    ext x
    refine composableArrows_ext ?_ fun i => ?_
    · exact NatTrans.naturality_apply π θ x
    · refine of_eq_of (congrArg (fun T : ComposableArrows FinPtd.{u} n'.unop.len => (T.obj i).card)
        (NatTrans.naturality_apply π θ x)) fun a _ _ => iff_of_eq (congrArg (fun y => v y a) ?_)
      change X.map _ (X.map θ x) =
        X.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom i)).op x
      rw [← Functor.map_comp_apply]
      rfl

theorem valuationMap_comp_proj (v : X _⦋0⦌ → ℕ → Prop) (hv : IsMonotoneValuation π v) :
    valuationMap π v hv ≫ proj = π :=
  rfl

/-- The valuation of a map to families of propositions. -/
def valOf (F : X ⟶ nerve PropFam.{u}) (x : X _⦋0⦌) (a : ℕ) : Prop :=
  ∃ h : a < ((F.app _ x).obj 0).card, ((F.app _ x).obj 0).mem ⟨a, h⟩

theorem valOf_valuationMap (v : X _⦋0⦌ → ℕ → Prop) (hv : IsMonotoneValuation π v) (x : X _⦋0⦌)
    (a : ℕ) :
    valOf (valuationMap π v hv) x a ↔ a < ((π.app _ x).obj 0).card ∧ v x a := by
  have hx : X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  exact ⟨fun ⟨h, hm⟩ => ⟨h, (congrArg (fun y => v y a) hx).mp hm⟩,
    fun ⟨h, hm⟩ => ⟨h, (congrArg (fun y => v y a) hx).mpr hm⟩⟩

/-- The vertices of the chain that a map takes at a simplex are its values at the vertices. -/
theorem obj_app_eq (F : X ⟶ nerve PropFam.{u}) {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (i : Fin (n.unop.len + 1)) :
    (F.app n x).obj i = (F.app _ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)).obj 0 := by
  rw [NatTrans.naturality_apply F]
  rfl

/-- The valuation of a map over `π` is monotone. -/
theorem isMonotoneValuation_valOf (F : X ⟶ nerve PropFam.{u}) (hF : F ≫ proj = π) :
    IsMonotoneValuation π (valOf F) := by
  subst hF
  rintro e a c ⟨ha, hc, h01, h⟩ ⟨ha', hm⟩
  have h1 : (F.app _ (X.δ 1 e)).obj 0 = (F.app _ e).obj 0 := by
    rw [SSet.δ_naturality_apply]
    rfl
  have h0 : (F.app _ (X.δ 0 e)).obj 0 = (F.app _ e).obj 1 := by
    rw [SSet.δ_naturality_apply]
    rfl
  have key : ∀ {P Q : PropFam.{u}} (_ : P = Q) (b : ℕ) (h : b < P.card), P.mem ⟨b, h⟩ →
      ∃ h' : b < Q.card, Q.mem ⟨b, h'⟩ := by
    rintro P _ rfl b h hb
    exact ⟨h, hb⟩
  obtain ⟨ha'', hm'⟩ := key h1 a ha' hm
  exact key h0.symm c hc (((F.app _ e).map (homOfLE h01)).2 ⟨a, ha''⟩ ⟨c, hc⟩ h hm')

/-- A map over `π` carries an edge to a coCartesian one exactly when every true member of its
target comes from a true member of its source. -/
theorem isCoCartesianEdge_app_iff (F : X ⟶ nerve PropFam.{u}) (hF : F ≫ proj = π) (e : X _⦋1⦌) :
    IsCoCartesianEdge proj (F.app _ e) ↔ ∀ c, valOf F (X.δ 0 e) c →
      ∃ a, Sends (π.app _ e) 0 1 a c ∧ valOf F (X.δ 1 e) a := by
  subst hF
  obtain ⟨P, Q, f, hf⟩ := ComposableArrows.mk₁_surjective (F.app _ e)
  have hval : ∀ (j : Fin 2) (R : PropFam.{u}), ((nerve PropFam.{u}).δ j (F.app _ e)).obj 0 = R →
      ∀ b, valOf F (X.δ j e) b ↔ ∃ h : b < R.card, R.mem ⟨b, h⟩ := by
    rintro j R rfl b
    unfold valOf
    rw [SSet.δ_naturality_apply]
  have hP := hval 1 P (by rw [hf]; rfl)
  have hQ := hval 0 Q (by rw [hf]; rfl)
  have hs : ∀ a c, Sends ((F ≫ proj).app _ e) 0 1 a c ↔
      ∃ (ha : a < P.card) (hc : c < Q.card), f.1 ⟨a, ha⟩ = some ⟨c, hc⟩ := fun a c => by
    rw [show (F ≫ proj).app _ e = ComposableArrows.mk₁ (index.map f) from
      (congrArg (proj.app _) hf).trans (nerveMap_app_mk₁ index f)]
    exact ⟨fun ⟨ha, hc, _, h⟩ => ⟨ha, hc, h⟩, fun ⟨ha, hc, h⟩ => ⟨ha, hc, Fin.zero_le _, h⟩⟩
  rw [hf, isCoCartesianEdge_iff]
  constructor
  · intro h c hc
    obtain ⟨hc, hm⟩ := (hQ c).1 hc
    obtain ⟨a, ha, hma⟩ := (h _).1 hm
    exact ⟨a, (hs a c).2 ⟨a.2, hc, ha⟩, (hP a).2 ⟨a.2, hma⟩⟩
  · intro h b
    refine ⟨fun hb => ?_, fun ⟨a, hab, ha⟩ => f.2 a b hab ha⟩
    obtain ⟨a, has, hva⟩ := h b ((hQ b).2 ⟨b.2, hb⟩)
    obtain ⟨ha, _, hab⟩ := (hs a b).1 has
    exact ⟨⟨a, ha⟩, hab, ((hP a).1 hva).2⟩

/-- Maps over `π` are determined by their valuations. -/
theorem hom_ext_valOf {F G : X ⟶ nerve PropFam.{u}} (h : F ≫ proj = G ≫ proj)
    (hv : ∀ x a, valOf F x a ↔ valOf G x a) : F = G := by
  ext n x
  refine composableArrows_ext (ConcreteCategory.congr_hom (congr_app h n) x) fun i => ?_
  refine (obj_app_eq F x i).trans (Eq.trans ?_ (obj_app_eq G x i).symm)
  let y := X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x
  have hcard : ((F.app _ y).obj 0).card = ((G.app _ y).obj 0).card :=
    (congrArg (fun T : ComposableArrows FinPtd.{u} 0 => (T.obj 0).card)
      (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) y) :)
  exact of_eq_of hcard fun a ha ha' =>
    ⟨fun hm => ((hv y a).1 ⟨ha, hm⟩).2, fun hm => ((hv y a).2 ⟨ha', hm⟩).2⟩

end InfinityCat.PropFam
