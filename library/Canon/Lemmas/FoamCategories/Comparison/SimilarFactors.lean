/-
Factors that differ by the names of their bases.
-/
import Canon.Lemmas.FoamCategories.Comparison.LinkFactor
import Canon.Lemmas.FoamCategories.Comparison.MarkExclusion
import Canon.Lemmas.FoamCategories.Comparison.UnionAlphabet
import Canon.Lemmas.FoamCategories.Comparison.VertexWeb

/-!
# Factors that differ by the names of their bases

A web of one vertex and no inner segments, over another ring, is the link between the alphabets
entering and leaving it: an arc joins two alphabets, a vertex an alphabet and a union.

* `FoamCat.ColouredKR.Factor.Renames`: equal up to the names of the bases.
* `FoamCat.ColouredKR.sameTotal_forall₂`: such lists have the same homology.
* `FoamCat.ColouredKR.renames_arc`, `FoamCat.ColouredKR.renames_vertex`: **arcs and vertices**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ τ : Type} [CommRing k] {wt : σ → ℤ} {γ : ℤ}

/-- `G'` is `G` with renamed basis. -/
def Factor.Renames (G G' : Factor k σ) : Prop :=
  ∃ e : G.Gen ≃ G'.Gen, ∀ g, G'.parity (e g) = G.parity g ∧ G'.homDegree (e g) = G.homDegree g ∧
    G'.qDegree (e g) = G.qDegree g ∧ G'.d (e g) = (G.d g).mapDomain e ∧
      G'.δ (e g) = (G.δ g).mapDomain e

/-- A factor is itself, renamed trivially. -/
theorem Factor.Renames.refl (G : Factor k σ) : G.Renames G :=
  ⟨Equiv.refl _, fun _ =>
    ⟨rfl, rfl, rfl, Finsupp.mapDomain_id.symm, Finsupp.mapDomain_id.symm⟩⟩

/-- **Lists of renamed factors have the same homology.** -/
theorem sameTotal_forall₂ {L L' : List (Factor k σ)} (h : List.Forall₂ Factor.Renames L L') :
    SameTotal wt wt γ (listFamily L) (listFamily L') ∧
      SameTotal wt wt γ (listFamily L') (listFamily L) := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 h
  let F' : Fin L.length → Factor k σ := fun i => L'[(i : ℕ)]'(hlen ▸ i.isLt)
  have hF : ∀ i, (listFamily L i).Renames (F' i) :=
    fun i => hget i.1 i.isLt (hlen ▸ i.isLt)
  choose e he using hF
  obtain ⟨h₁, h₂⟩ := sameTotal_equiv (wt := wt) (γ := γ) (F := listFamily L) (F' := F') e 0
    (by simp) (fun i g => (he i g).1) (fun i g => (he i g).2.1)
    (fun i g => by simpa using (he i g).2.2.1) (fun i g => (he i g).2.2.2.1)
    fun i g => (he i g).2.2.2.2
  exact ⟨h₁.trans (sameTotal_congr hlen fun _ => rfl),
    (sameTotal_congr hlen.symm fun _ => rfl).trans h₂⟩

variable {c : ℕ}

/-- A set of rows renamed by an equation of their numbers. -/
theorem differential_finCongr {R : Type*} [CommRing R] {c' : ℕ} (h : c = c') (a b : Fin c → R)
    (a' b' : Fin c' → R) (ha : ∀ r, a' (finCongr h r) = a r) (hb : ∀ r, b' (finCongr h r) = b r)
    (S : Finset (Fin c)) :
    differential a' b' (Finsupp.single ((finCongr h).finsetCongr S) 1) =
      (differential a b (Finsupp.single S 1)).mapDomain (finCongr h).finsetCongr := by
  subst h
  obtain rfl : a' = a := funext fun r => by simpa using ha r
  obtain rfl : b' = b := funext fun r => by simpa using hb r
  have e : ((finCongr (rfl : c = c)).finsetCongr : Finset (Fin c) → Finset (Fin c)) = id :=
    funext fun T => by simp
  simp only [e, id_eq, Finsupp.mapDomain_id]

section Vertex

variable {B P : Type} {col : B → ℕ} {colP : P → ℕ} (W : MarkedWeb B col) [IsEmpty W.Inner]
  (φ : B → P) (hφ : ∀ b, colP (φ b) = col b)
  (ψ : MvPolynomial (Σ p, Fin (colP p)) k →ₐ[k] MvPolynomial τ k)

/-- **A web of one vertex without inner segments is a link.** -/
theorem renames_link_of_vertex (v₀ : Fin W.numVertices) (hone : ∀ v, v = v₀) (N : ℕ) {m : ℕ}
    (hm : W.size v₀ = m) (u v : Fin m → MvPolynomial τ k)
    (hu : ∀ i : Fin m, ψ (segmentHom W φ hφ ((W.unionPoly k (W.outs v₀)).coeff ((i : ℕ) + 1))) =
      u i)
    (hv : ∀ i : Fin m, ψ (segmentHom W φ hφ ((W.unionPoly k (W.ins v₀)).coeff ((i : ℕ) + 1))) =
      v i) :
    ((Factor.ofWeb k N W φ hφ).map ψ.toRingHom).Renames (Factor.link N W.shift u v) := by
  classical
  subst hm
  have hrows : W.numRows = W.size v₀ := by
    rw [MarkedWeb.numRows, Finset.sum_eq_single v₀ (fun w _ hw => (hw (hone w)).elim) (by simp)]
  have hrow : ∀ r : Fin W.numRows, W.row r = ⟨v₀, finCongr hrows r⟩ := fun r => by
    have e : ((W.rowAt (W.row r).1 (W.row r).2 : Fin W.numRows) : ℕ) = r :=
      congrArg Fin.val (W.rowAt_row r)
    revert e
    generalize W.row r = x
    intro e
    obtain ⟨w, i⟩ := x
    obtain rfl := hone w
    refine congrArg (Sigma.mk w) (Fin.ext ?_)
    have h0 : (w : ℕ) = 0 := Nat.eq_zero_of_not_pos fun hp =>
      hp.ne (congrArg Fin.val (hone ⟨0, w.pos⟩))
    refine Eq.trans ?_ e
    change (i : ℕ) = ((finSigmaFinEquiv (⟨w, i⟩ : Σ v, Fin (W.size v))) : ℕ)
    rw [finSigmaFinEquiv_apply, Finset.sum_eq_zero fun j _ => absurd j.isLt (by simp only; omega),
      zero_add]
  let a : Fin W.numRows → MvPolynomial τ k := fun r => ψ (segmentHom W φ hφ (W.rowLeft k N r))
  let b : Fin W.numRows → MvPolynomial τ k := fun r => ψ (segmentHom W φ hφ (W.rowRight k r))
  have hψs : ∀ p, (ψ.comp (segmentHom W φ hφ)) p = ψ (segmentHom W φ hφ p) := fun _ => rfl
  have hb : ∀ r, (fun i => u i - v i) (finCongr hrows r) = b r := fun r => by
    simp only [b, MarkedWeb.rowRight_eq, Polynomial.coeff_sub, map_sub]
    rw [hrow r, hu, hv]
  have ha : ∀ r, telescopingQuotient k (powerSumInElementary k (W.size v₀) N) u v
      (finCongr hrows r) = a r := fun r => by
    simp only [a, MarkedWeb.rowLeft]
    rw [hrow r, ← hψs, map_telescopingQuotient]
    refine congr_fun (congr_arg₂ _ (funext fun i => ?_) (funext fun i => ?_)) _
    · simp only [Function.comp_apply, AlgHom.comp_apply, MarkedWeb.esymmUnion]
      exact ((hu i).symm.trans (by rw [MarkedWeb.unionPoly]; rfl))
    · simp only [Function.comp_apply, AlgHom.comp_apply, MarkedWeb.esymmUnion]
      exact ((hv i).symm.trans (by rw [MarkedWeb.unionPoly]; rfl))
  refine ⟨(noInnerEquiv W).trans (finCongr hrows).finsetCongr, fun g => ?_⟩
  obtain ⟨S, μ⟩ := g
  obtain rfl : μ = 0 := Finsupp.ext fun v => isEmptyElim v.1
  have he : (noInnerEquiv W).trans (finCongr hrows).finsetCongr (S, 0) =
      (finCongr hrows).finsetCongr S := rfl
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · change (((finCongr hrows).finsetCongr S).card : ZMod 2) = (S.card : ZMod 2)
    rw [Equiv.finsetCongr_apply, Finset.card_map]
  · change rowsDegree ((N : ℤ) + 1) W.shift _ ((finCongr hrows).finsetCongr S) =
      W.genDegree N S + Finsupp.weight MarkedWeb.varDegree (0 : W.InnerVar →₀ ℕ)
    rw [map_zero, add_zero, MarkedWeb.genDegree, rowsDegree, Equiv.finsetCongr_apply,
      Finset.sum_map]
    refine congrArg (W.shift + ·) (Finset.sum_congr rfl fun r _ => ?_)
    simp only [MarkedWeb.rowDegree, Equiv.coe_toEmbedding]
    rw [show ((W.row r).2 : ℕ) = (finCongr hrows r : ℕ) from
      congrArg (fun x : Σ v, Fin (W.size v) => (x.2 : ℕ)) (hrow r)]
    ring
  · change differential _ _ (Finsupp.single ((finCongr hrows).finsetCongr S) 1) = _
    refine (differential_finCongr hrows a b _ _ ha hb S).trans ?_
    change _ = Finsupp.mapDomain _ (Finsupp.mapRange ψ (map_zero ψ)
      (expand W φ hφ (W.differential k N (Finsupp.single S (W.innerMonomial k 0)))))
    rw [show W.innerMonomial k 0 = 1 by simp [MarkedWeb.innerMonomial], expand_eq_mapRange,
      ← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
    refine Eq.trans ?_ Finsupp.mapDomain_comp
    rw [← Finsupp.mapRange_comp _ _ _ _ (by simp)]
    refine congrArg₂ Finsupp.mapDomain rfl ?_
    rw [MarkedWeb.differential, differential, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul]
    refine Eq.trans ?_ (map_sum (Finsupp.mapRange.addMonoidHom
      ((ψ.comp (segmentHom W φ hφ)).toRingHom.toAddMonoidHom)) _ _).symm
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    simp [a, b, apply_ite ψ, apply_ite (segmentHom W φ hφ)]
  · change (0 : _ →₀ MvPolynomial τ k) =
      Finsupp.mapDomain _ (Finsupp.mapRange ψ.toRingHom (map_zero _) 0)
    rw [Finsupp.mapRange_zero (hf := map_zero ψ.toRingHom)]
    exact Finsupp.mapDomain_zero.symm

/-- The values of the alphabet of an end of a web. -/
def endAlphabet (b : B) (i : Fin (col b)) : MvPolynomial τ k :=
  ψ (boundaryAt k φ hφ (X ⟨b, i⟩))

/-- The coefficients of the polynomial of ends are the values of the unions of their
alphabets. -/
theorem coeff_unionPoly_ends (l : List B) (j : ℕ) :
    ψ (segmentHom W φ hφ ((W.unionPoly k (l.map Sum.inl)).coeff j)) =
      ((l.map fun b => alphabetPoly (endAlphabet φ hφ ψ b)).prod).coeff j := by
  let Φ : MvPolynomial W.Var k →+* MvPolynomial τ k := (ψ.comp (segmentHom W φ hφ)).toRingHom
  change Φ _ = _
  rw [← Polynomial.coeff_map, MarkedWeb.unionPoly, Polynomial.map_list_prod, List.map_map,
    List.map_map]
  refine congrArg (fun p : Polynomial (MvPolynomial τ k) => p.coeff j) (congrArg List.prod
    (List.map_congr_left fun b _ => ?_))
  rw [Function.comp_apply, Function.comp_apply, segmentPoly_map_eq]
  refine congrArg alphabetPoly (funext fun i => ?_)
  change ψ (segmentHom W φ hφ (X ⟨Sum.inl b, i⟩)) = _
  rw [segmentHom, AlgHom.comp_apply, rename_X]
  rfl

end Vertex

section Pieces

variable {P : Type} {colP : P → ℕ} (N : ℕ)
  (ψ : MvPolynomial (Σ p, Fin (colP p)) k →ₐ[k] MvPolynomial τ k)

instance (a c : ℕ) (split : Bool) : IsEmpty (vertexWeb a c split).Inner :=
  inferInstanceAs (IsEmpty Empty)

/-- **An arc is the link between its two ends.** -/
theorem renames_arc (φ : Fin 2 → P) (hφ : ∀ b, colP (φ b) = c) :
    ((Factor.ofWeb k N (arcWeb c) φ hφ).map ψ.toRingHom).Renames
      (Factor.link N 0 (endAlphabet φ hφ ψ 0) (endAlphabet φ hφ ψ 1)) := by
  have hshift : (arcWeb c).shift = 0 := by
    simp [MarkedWeb.shift, arcWeb, MarkedWeb.pairProductSum, MarkedWeb.colour]
  have key : ∀ (b : Fin 2) (i : Fin c), ψ (segmentHom (arcWeb c) φ hφ
      (((arcWeb c).unionPoly k [Sum.inl b]).coeff ((i : ℕ) + 1))) = endAlphabet φ hφ ψ b i := by
    intro b i
    refine (coeff_unionPoly_ends (arcWeb c) φ hφ ψ [b] _).trans ?_
    rw [List.map_singleton, List.prod_singleton, coeff_succ_alphabetPoly, dif_pos i.isLt]
  rw [← hshift]
  exact renames_link_of_vertex _ φ hφ ψ (0 : Fin 1) (fun v => Subsingleton.elim (α := Fin 1) _ _)
    N (by simp [MarkedWeb.size, MarkedWeb.colour, arcWeb]) _ _ (key 0) (key 1)

/-- **A vertex is a link between an alphabet and a union.** -/
theorem renames_vertex {n a c : ℕ} (hn : a + c = n) (split : Bool) (φ : Fin 3 → P)
    (hφ : ∀ b, colP (φ b) = ![a, c, a + c] b) :
    let u := unionAlphabet n (endAlphabet φ hφ ψ (0 : Fin 3)) (endAlphabet φ hφ ψ (1 : Fin 3))
    let w : Fin n → MvPolynomial τ k := fun i => endAlphabet φ hφ ψ (2 : Fin 3) (Fin.cast hn.symm i)
    ((Factor.ofWeb k N (vertexWeb a c split) φ hφ).map ψ.toRingHom).Renames
      (if split then Factor.link N (-((a * c : ℕ) : ℤ)) u w else Factor.link N 0 w u) := by
  subst hn
  intro u w
  have hone : ∀ v : Fin (vertexWeb a c split).numVertices, v = (0 : Fin 1) :=
    fun v => Subsingleton.elim (α := Fin 1) _ _
  have key : ∀ i : Fin (a + c),
      ψ (segmentHom (vertexWeb a c split) φ hφ (((vertexWeb a c split).unionPoly k
        [Sum.inl 0, Sum.inl 1]).coeff ((i : ℕ) + 1))) = u i ∧
      ψ (segmentHom (vertexWeb a c split) φ hφ (((vertexWeb a c split).unionPoly k
        [Sum.inl 2]).coeff ((i : ℕ) + 1))) = w i := by
    intro i
    constructor
    · refine (coeff_unionPoly_ends (vertexWeb a c split) φ hφ ψ [0, 1] _).trans ?_
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    · refine (coeff_unionPoly_ends (vertexWeb a c split) φ hφ ψ [2] _).trans ?_
      rw [List.map_singleton, List.prod_singleton, coeff_succ_alphabetPoly,
        dif_pos (show (i : ℕ) < ![a, c, a + c] 2 from i.isLt)]
      rfl
  cases split
  · have hshift : (vertexWeb a c false).shift = 0 := by
      simp [MarkedWeb.shift, vertexWeb, MarkedWeb.pairProductSum, MarkedWeb.colour]
    simp only [Bool.false_eq_true, if_false, ← hshift]
    exact renames_link_of_vertex _ φ hφ ψ _ hone N
      (by simp [MarkedWeb.size, MarkedWeb.colour, vertexWeb]) _ _
      (fun i => (key i).2) fun i => (key i).1
  · have hshift : (vertexWeb a c true).shift = -((a * c : ℕ) : ℤ) := by
      simp [MarkedWeb.shift, vertexWeb, MarkedWeb.pairProductSum, MarkedWeb.colour]
    simp only [if_true, ← hshift]
    exact renames_link_of_vertex _ φ hφ ψ _ hone N
      (by simp [MarkedWeb.size, MarkedWeb.colour, vertexWeb]) _ _
      (fun i => (key i).1) fun i => (key i).2

end Pieces

end FoamCat.ColouredKR

end
